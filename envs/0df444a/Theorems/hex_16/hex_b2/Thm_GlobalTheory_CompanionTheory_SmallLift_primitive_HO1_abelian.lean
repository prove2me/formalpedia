-- Prove2me | Theorems.hex_16.hex_b2.Thm_GlobalTheory_CompanionTheory_SmallLift_primitive_HO1_abelian
-- name    : GlobalTheory.CompanionTheory.SmallLift.primitive_HO1_abelian
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:28:00.999703+00:00
-- url     : https://prove2.me/theorems/16b2207a-095d-5b70-8a70-2e7993ffe234
-- title:
--   Small Lift: primitive HO1 abelian
-- statement:
--   The Small Lift construction uses the primitive HO1 abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveTorsorClassAdditive.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveTorsorClassAdditive.lean#L9-L18

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_e2.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleRestrictCompositeInjectiveCohomologyFo
import Definitions.hex_f3.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveTorsorClassAdditive
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallLift

theorem GlobalTheory.CompanionTheory.SmallLift.primitive_HO1_abelian : DescentSt → LowSt → AxOSt → AllAb fun _ _ A _ _ ↦ ∀ (c : HO1 A.hom) (a b d : HO1 (A ⊗ A).hom), IsPullO (wOver (fst A A * snd A A)) c a → IsPullO (wOver (fst A A)) c b → IsPullO (wOver (snd A A)) c d → a = b + d := by sorry
