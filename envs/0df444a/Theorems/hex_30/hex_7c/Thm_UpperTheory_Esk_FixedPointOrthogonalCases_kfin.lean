-- Prove2me | Theorems.hex_30.hex_7c.Thm_UpperTheory_Esk_FixedPointOrthogonalCases_kfin
-- name    : UpperTheory.Esk.FixedPointOrthogonalCases.kfin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:09:42.40649+00:00
-- url     : https://prove2.me/theorems/307c3b4e-57f5-5d08-b945-fbbffa19a79a
-- title:
--   Fixed Point Orthogonal Cases: kfin
-- statement:
--   The Fixed Point Orthogonal Cases construction uses the kfin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicTailEstimateProof.lean#L176-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicTailEstimateProof.lean#L176-L225

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_f4.hex_44.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Qminor
import Definitions.hex_aa.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicTailEstimateProof
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FixedPointOrthogonalCases
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.FixedPointOrthogonalCases.kfin (hB : B1b) (k : InfinitePlace F → ℕ) (f : X (InfinitePlace F) × GF F → ℂ) (φ : TR.Sm F 2)
    (hrel : Rel k f φ.1) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun r => TR.cptRep F 2 r φ)) := by sorry
