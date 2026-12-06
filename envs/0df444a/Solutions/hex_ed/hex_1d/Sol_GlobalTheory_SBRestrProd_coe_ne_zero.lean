-- Prove2me | solution 1 for GlobalTheory.SBRestrProd.coe_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:32.398003+00:00
-- url     : https://prove2.me/submissions/5c386a23-e890-485f-8ba7-856f7aaf5135

import Mathlib
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.SBRestrProd
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.SBRestrProd
theorem _root_.solution {d : 𝓞 F} (hd : d ≠ 0) : (d : F) ≠ 0 := by
  rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)]
end GlobalTheory.SBRestrProd
