-- Prove2me | Theorems.hex_0e.hex_71.Thm_GlobalTheory_TwoLattices_smul_kn_pos
-- name    : GlobalTheory.TwoLattices.smul_kn_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:39:47.962635+00:00
-- url     : https://prove2.me/theorems/0e7149a9-75b3-582a-afa9-424bd090f9ca
-- title:
--   Two Lattices: smul kn pos
-- statement:
--   The Two Lattices construction uses the smul kn pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStabMono.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStabMono.lean#L65-L76

import Mathlib
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabMono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
variable {W X : Type} [AddCommGroup W] [Module ℂ W]
variable {f : X → G → W} {ι : Type} {p : ι → X × G} (hs : Submodule.span ℂ (Set.range fun i => f (p i).1 (p i).2) = ⊤)
include hs

theorem GlobalTheory.TwoLattices.smul_kn_pos {δ : G} (hδ : δ ∈ acts f) {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hb : IsPos b) : ∃ b', IsPos b' ∧ kn f b' = δ • kn f b := by sorry
