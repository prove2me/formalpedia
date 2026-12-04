-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.afIso_tmul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:00:34.958824+00:00
-- url     : https://prove2.me/submissions/dd6bfce7-2c85-48af-ace4-2b587ffccf9a

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_60.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_finiteAdele_baseChange_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (x : E) : afIso F E (x ⊗ₜ[F] 1) = algebraMap E _ x :=
  (GlobalTheory.AdeleBaseChange.exists_finiteAdele_baseChange_equiv F E).choose_spec.1 x
end GlobalTheory.Mem.Col2
