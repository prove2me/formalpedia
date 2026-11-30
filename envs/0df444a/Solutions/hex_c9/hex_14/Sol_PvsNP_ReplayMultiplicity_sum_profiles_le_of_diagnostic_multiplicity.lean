-- Prove2me | solution 1 for PvsNP.ReplayMultiplicity.sum_profiles_le_of_diagnostic_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T18:27:36.608422+00:00
-- url     : https://prove2.me/submissions/7dcd1c8d-0622-49b9-8051-24b354eebb54

import Mathlib

namespace PvsNPReplayMultiplicity

/-- Distinct replay profiles of one anchor remain distinct, while
the diagnostic prefix bounds how many anchors can give the same word. -/
theorem sum_profiles_le_of_diagnostic_multiplicity
    {Anchor Profile Word Signature : Type*} [DecidableEq Word] [DecidableEq Signature]
    (anchors : Finset Anchor) (profiles : Anchor → Finset Profile) (accepted : Finset Word)
    (replay : Anchor → Profile → Word) (signature : Anchor → Signature)
    (readSignature : Word → Signature) (multiplicity : ℕ)
    (valid : ∀ a ∈ anchors, ∀ p ∈ profiles a, replay a p ∈ accepted)
    (injective : ∀ a ∈ anchors, Set.InjOn (replay a) (profiles a : Set Profile))
    (preserved : ∀ a ∈ anchors, ∀ p ∈ profiles a, readSignature (replay a p) = signature a)
    (maxFiber : ∀ word ∈ accepted,
      (anchors.filter (fun a => signature a = readSignature word)).card ≤ multiplicity) :
    (∑ a ∈ anchors, (profiles a).card) ≤ multiplicity * accepted.card := by
  classical
  let alternatives := anchors.sigma profiles
  let emit (alternative : Sigma (fun _ : Anchor => Profile)) : Word :=
    replay alternative.1 alternative.2
  have mapsTo : ∀ a ∈ alternatives, emit a ∈ accepted := by
    rintro ⟨anchor, profile⟩ member
    exact valid anchor (Finset.mem_sigma.mp member).1 profile (Finset.mem_sigma.mp member).2
  have fiberBound (word : Word) (wordMem : word ∈ accepted) :
      (alternatives.filter (fun pair => emit pair = word)).card ≤ multiplicity := by
    let possible := anchors.filter (fun a => signature a = readSignature word)
    have mapped (pair : Sigma (fun _ : Anchor => Profile))
        (found : pair ∈ alternatives.filter (fun pair => emit pair = word)) : pair.1 ∈ possible := by
      obtain ⟨inside, same⟩ := Finset.mem_filter.mp found
      obtain ⟨anchorMem, profileMem⟩ := Finset.mem_sigma.mp inside
      have agrees := preserved pair.1 anchorMem pair.2 profileMem
      exact Finset.mem_filter.mpr ⟨anchorMem, agrees.symm.trans (congrArg readSignature same)⟩
    have unique : Set.InjOn (fun pair : Sigma (fun _ : Anchor => Profile) => pair.1)
        ((alternatives.filter (fun pair => emit pair = word)) : Set _) := by
      rintro ⟨a, p⟩ hp ⟨b, q⟩ hq sameAnchor
      change a = b at sameAnchor
      subst b
      obtain ⟨pPair, pWord⟩ := Finset.mem_filter.mp hp
      obtain ⟨qPair, qWord⟩ := Finset.mem_filter.mp hq
      have sameProfile := injective a (Finset.mem_sigma.mp pPair).1
        (Finset.mem_sigma.mp pPair).2 (Finset.mem_sigma.mp qPair).2 (pWord.trans qWord.symm)
      change p = q at sameProfile
      rw [sameProfile]
    exact (Finset.card_le_card_of_injOn _ mapped unique).trans (maxFiber word wordMem)
  exact (Finset.card_sigma anchors profiles).symm.le.trans
    (Finset.card_le_mul_card_image_of_maps_to mapsTo multiplicity fiberBound)


end PvsNPReplayMultiplicity

theorem solution
    {Anchor Profile Word Signature : Type*} [DecidableEq Word] [DecidableEq Signature]
    (anchors : Finset Anchor) (profiles : Anchor → Finset Profile) (accepted : Finset Word)
    (replay : Anchor → Profile → Word) (signature : Anchor → Signature)
    (readSignature : Word → Signature) (multiplicity : ℕ)
    (valid : ∀ a ∈ anchors, ∀ p ∈ profiles a, replay a p ∈ accepted)
    (injective : ∀ a ∈ anchors, Set.InjOn (replay a) (profiles a : Set Profile))
    (preserved : ∀ a ∈ anchors, ∀ p ∈ profiles a, readSignature (replay a p) = signature a)
    (maxFiber : ∀ word ∈ accepted,
      (anchors.filter (fun a => signature a = readSignature word)).card ≤ multiplicity) :
    (∑ a ∈ anchors, (profiles a).card) ≤ multiplicity * accepted.card := by
  exact PvsNPReplayMultiplicity.sum_profiles_le_of_diagnostic_multiplicity anchors profiles
    accepted replay signature readSignature multiplicity valid injective preserved maxFiber
