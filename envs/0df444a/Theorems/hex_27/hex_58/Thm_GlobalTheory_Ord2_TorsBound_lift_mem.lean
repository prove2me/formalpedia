-- Prove2me | Theorems.hex_27.hex_58.Thm_GlobalTheory_Ord2_TorsBound_lift_mem
-- name    : GlobalTheory.Ord2.TorsBound.lift_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:20:13.665078+00:00
-- url     : https://prove2.me/theorems/275840fc-2993-52b1-8331-1156e6a01603
-- title:
--   Tors Bound: lift mem
-- statement:
--   The Tors Bound construction uses the lift mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardPrimePowTorsionSelmerClassesModPrimePowBound.lean#L98-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardPrimePowTorsionSelmerClassesModPrimePowBound.lean#L98-L127

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramified
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardPrimePowTorsionSelmerClassesModPrimePowBound
import Theorems.hex_b3.hex_90.Thm_Formalism_L2_FormalSeriesBounds_Cart_lift_mem
import Theorems.hex_dd.hex_51.Thm_Formalism_L2_FormalSeriesBounds_Sys_lift_mem
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_c2.hex_36.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_lift_mem
import Theorems.hex_16.hex_00.Thm_GlobalTheory_FrameValue_lift_mem
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_92.hex_49.Thm_GlobalTheory_Reg_TieUniq_lift_mem
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_5a.Thm_ReciprocityTheory_AnForm_R_WData_lift_mem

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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.TorsBound
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
variable (c : Coef l) (V : R2 Ω l) (m k : ℕ) (z : G ℚ Ω → Fin 2 → Qbar l) (x : Fin 2 → Qbar l)

theorem GlobalTheory.Ord2.TorsBound.lift_mem (hVO : ∀ s i j, mat V s i j ∈ c.O) (hz : ∀ s i, z s i ∈ c.O) (hx : ∀ i, x i ∈ c.O)
    (hxc : ∀ s, Cv (m + k) (((l : ℕ) : Qbar l) ^ m • z s) (cobd V s x)) (s : G ℚ Ω) (j : Fin 2) :
    lift V m k z x s j ∈ c.O := by sorry
