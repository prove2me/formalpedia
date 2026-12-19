-- Prove2me | Theorems.hex_25.hex_24.Thm_GlobalTheory_HilbertThetaSeries_SlashCocycle_denom_cmp_mul
-- name    : GlobalTheory.HilbertThetaSeries.SlashCocycle.denom_cmp_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:06:58.658115+00:00
-- url     : https://prove2.me/theorems/2524b256-dec3-5bf2-a44f-fd78cdb53fed
-- title:
--   Slash Cocycle: denom cmp mul
-- statement:
--   The Slash Cocycle construction uses the denom cmp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSlashUnnormalizedConstMul.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSlashUnnormalizedConstMul.lean#L26-L30

import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Theorems.hex_8e.hex_1a.Thm_Formalism_BranchingDeterminantCap_GoodDualLattice_denom
import Theorems.hex_66.hex_95.Thm_Formalism_DivisionValues_GluingInclusion_denom
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_0b.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_denom
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_NormSum_RepAt_denom
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_26.hex_95.Thm_PIW_AdelClassFin_DictGen_denom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.SlashCocycle
open UpperHalfPlane hiding I
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.SlashCocycle.denom_cmp_mul (v : InfinitePlace F) (h h' : GL (Fin 2) (InfinitePlace F → ℝ)) (hh' : Pos h') (z : ℍ) :
    denom (cmp v h * cmp v h') z = denom (cmp v h) ((cmp v h' • z : ℍ) : ℂ) * denom (cmp v h') z := by sorry
