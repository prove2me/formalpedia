-- Prove2me | solution 1 for V7.Stage1E03.fullShape_prefixes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:21:38.770015+00:00
-- url     : https://prove2.me/submissions/cdf06de2-ce2e-45af-a266-eaf9e7424f95

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable
namespace V7.Stage1E03
theorem _root_.solution {inst : PositiveInstance 2 d x0}
    {eps M : ℝ} {n : ℕ} {report : TrialReport d}
    (hshape : FullReportShape inst eps M n report) :
    report.trace <+: sourcePlannedTrace inst M n ∧
    report.checkedGuards <+: sourceGuardSchedule inst M n := by
  rcases hshape with hA | hI | hT | hS | hR
  · rcases hA with ⟨r, hr, failed, hledger, hpairs, hkind, ht, hg, htl, hgl⟩
    exact ⟨ht, hg⟩
  · rcases hI with ⟨failed, hledger, hpairs, hkind, htrace, hguards⟩
    constructor
    · rw [htrace]
      unfold sourcePlannedTrace
      exact List.prefix_append _ _
    · exact hguards
  · rcases hT with ⟨failed, hledger, hpairs, hkind, htrace, hguards⟩
    exact ⟨htrace ▸ List.prefix_refl _, hguards ▸ List.prefix_refl _⟩
  · rcases hS with ⟨terminal, hout, hterminal, htrace, hguards, hpairs, hall, hn⟩
    exact ⟨htrace ▸ List.prefix_refl _, hguards ▸ List.prefix_refl _⟩
  · rcases hR with ⟨terminal, hout, hterminal, htrace, hguards, hpairs, hall, hn⟩
    exact ⟨htrace ▸ List.prefix_refl _, hguards ▸ List.prefix_refl _⟩
end V7.Stage1E03
