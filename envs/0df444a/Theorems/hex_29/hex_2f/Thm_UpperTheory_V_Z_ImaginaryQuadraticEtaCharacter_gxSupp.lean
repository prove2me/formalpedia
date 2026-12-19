-- Prove2me | Theorems.hex_29.hex_2f.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_gxSupp
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxSupp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:59:01.890469+00:00
-- url     : https://prove2.me/theorems/292f04db-cfc2-5b9f-ae81-5c893f829afc
-- title:
--   Imaginary Quadratic Eta Character: gx Supp
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the gx Supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxSupp.lean#L291-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxSupp.lean#L291-L335

import Definitions.hex_d2.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxDefs
import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_WinUpDown
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_7d.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleLeviTransport
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Definitions.hex_99.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FixedNeBotOfIsSubquotientOfIsCompact
import Definitions.hex_41.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxSupp
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_8d.hex_6c.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_pol
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_4d.hex_01.Thm_GlobalTheory_Parabolic_mem_levi
import Theorems.hex_a5.hex_5b.Thm_GroundTheory_Automorphic_GodementJacquet_coe_centralUnif
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff)
open GroundTheory.Automorphic.Parabolic (levi parabolicInd mem_levi leviUnipotent)
open GroundTheory.Automorphic.GodementJacquet (centralUnif coe_centralUnif)
open scoped Classical
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter GroundTheory.Automorphic.GodementJacquet GroundTheory.Automorphic.Parabolic

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxSupp {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V} {s : Multiset (IrrGL F)}
    (hs : HasSupport π s) {β : Fin n → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (levi F n β) W} (hi : σ.IsIrreducible) (hc : GroundTheory.Automorphic.Parabolic.IsCuspidal σ)
    (ι : Representation.IntertwiningMap π (parabolicInd F n β σ)) (hι : Function.Injective ι) {ω : Set.range β → ℂ}
    (hω : ∀ b v, σ (blockUnif F b) v = ω b • v) : pol s 1 = polF σ ω := by sorry
