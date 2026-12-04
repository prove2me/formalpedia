-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DetSpec.compAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:28.824975+00:00
-- url     : https://prove2.me/submissions/0a00da54-e644-44d4-841c-1e02fce8c180

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Theorems.hex_d7.hex_f9.Thm_GlobalTheory_Mem_Col2_adAt_finAf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {n : ℕ}
  {hc : Formalism.BasicNotions.CMData F E}
namespace GlobalTheory.Mem.Col2.DetSpec
theorem _root_.solution {g : GL (Fin n) (AfE F E)} {a : Ideles E} (h : IsDetLift hc g a) (P : HeightOneSpectrum (𝓞 E)) :
    compAt P a = adAt F P (g : Matrix (Fin n) (Fin n) (AfE F E)).det *
      adAt F P (Formalism.UG.sigR hc.sig _ (finAf F E a : AfE F E)) := by
  have e : finAf F E a = Matrix.GeneralLinearGroup.det g * conjId hc.sig (finAf F E a) := by
    rw [← h]
    exact (div_mul_cancel _ _).symm
  rw [← map_mul, ← adAt_finAf F]
  exact congrArg (fun u : (AfE F E)ˣ => adAt F P u) e
end GlobalTheory.Mem.Col2.DetSpec
