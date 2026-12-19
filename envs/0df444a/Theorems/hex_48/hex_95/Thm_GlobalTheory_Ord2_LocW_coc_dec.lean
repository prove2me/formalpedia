-- Prove2me | Theorems.hex_48.hex_95.Thm_GlobalTheory_Ord2_LocW_coc_dec
-- name    : GlobalTheory.Ord2.LocW.coc_dec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T12:28:57.354222+00:00
-- url     : https://prove2.me/theorems/48959842-a99d-5e4d-989c-e40c4d4adb86
-- title:
--   Loc W: coc dec
-- statement:
--   The Loc W construction uses the coc dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalHeightFrobeniusPlace.lean#L175-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalHeightFrobeniusPlace.lean#L175-L197

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameCochainCocycleExtensionStatement
import Definitions.hex_af.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalHeightFrobeniusPlace
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.LocW
open GlobalTheory.Ord2.CupCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.LocW.coc_dec [IsAlgClosure ℚ Ω] {B : ValuationSubring Ω} {w : Pl} {τ : G ℚ Ω}
    (hB : IsPlaceOver B w) (hτ : IsFrob B (normV w) τ) {L : ℝ}
    (A : G ℚ Ω → Matrix (Fin 2) (Fin 2) (Qbar l)) (hA : ∀ s i j, ‖A s i j‖ ≤ 1)
    (c : G ℚ Ω → Fin 2 → Qbar l) (hc : Continuous c) (hmul : ∀ s t, c (s * t) = c s + A s *ᵥ c t)
    (hI : ∀ a ∈ Ine (F := ℚ) B, c a = 0) (hτc : ∀ i, ‖c τ i‖ ≤ L) :
    ∀ s ∈ Dec (F := ℚ) B, ∀ i, ‖c s i‖ ≤ L := by sorry
