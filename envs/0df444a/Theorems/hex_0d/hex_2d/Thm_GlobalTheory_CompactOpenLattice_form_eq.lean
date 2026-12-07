-- Prove2me | Theorems.hex_0d.hex_2d.Thm_GlobalTheory_CompactOpenLattice_form_eq
-- name    : GlobalTheory.CompactOpenLattice.form_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:03:25.922486+00:00
-- url     : https://prove2.me/theorems/0d2d11b7-8444-560f-ae18-f7a22fa0926b
-- title:
--   Compact Open Lattice: form eq
-- statement:
--   The Compact Open Lattice construction uses the form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L184-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L184-L265

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenLattice
open Filter Topology GlobalTheory.SchurLin ComplexConjugate
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable (Q : (V → ℂ) → (V → ℂ) → ℂ)

theorem GlobalTheory.CompactOpenLattice.form_eq (U : AddSubgroup V) (hUo : IsOpen (U : Set V)) (hUc : IsCompact (U : Set V))
    (hadd : ∀ f ∈ SB V, ∀ f' ∈ SB V, ∀ g ∈ SB V, Q (f + f') g = Q f g + Q f' g)
    (hsmul : ∀ (c : ℂ), ∀ f ∈ SB V, ∀ g ∈ SB V, Q (c • f) g = c * Q f g)
    (hadd' : ∀ f ∈ SB V, ∀ g ∈ SB V, ∀ g' ∈ SB V, Q f (g + g') = Q f g + Q f g')
    (hsmul' : ∀ (c : ℂ), ∀ f ∈ SB V, ∀ g ∈ SB V, Q f (c • g) = conj c * Q f g)
    (htr : ∀ Z : V, ∀ f ∈ SB V, ∀ g ∈ SB V, Q (fun Y => f (Y + Z)) (fun Y => g (Y + Z)) = Q f g)
    (χ : V → V → ℂ)
    (hχ : ∀ Z : V, ∀ f ∈ SB V, ∀ g ∈ SB V, Q (fun Y => χ Z Y * f Y) (fun Y => χ Z Y * g Y) = Q f g)
    (hχadd : ∀ Z Y Y', χ Z (Y + Y') = χ Z Y * χ Z Y')
    (hχn : ∀ Z Y, χ Z Y * conj (χ Z Y) = 1)
    (hsep : ∀ Y ∉ U, ∃ Z, χ Z Y ≠ 1 ∧ ∀ u ∈ U, χ Z u = 1)
    {f g : V → ℂ} (hf : f ∈ SB V) (hg : g ∈ SB V)
    (hfi : ∀ Y, ∀ u ∈ U, f (Y + u) = f Y) (hgi : ∀ Y, ∀ u ∈ U, g (Y + u) = g Y)
    (S : Finset (V ⧸ U)) (hSf : ∀ Y, f Y ≠ 0 → (QuotientAddGroup.mk Y : V ⧸ U) ∈ S)
    (hSg : ∀ Y, g Y ≠ 0 → (QuotientAddGroup.mk Y : V ⧸ U) ∈ S) :
    Q f g = Q ((U : Set V).indicator 1) ((U : Set V).indicator 1) * ∑ q ∈ S, f q.out * conj (g q.out) := by sorry
