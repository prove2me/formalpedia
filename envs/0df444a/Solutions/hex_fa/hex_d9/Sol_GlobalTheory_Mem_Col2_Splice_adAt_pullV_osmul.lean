-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Splice.adAt_pullV_osmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:02:40.048198+00:00
-- url     : https://prove2.me/submissions/8e7712a4-f7c1-4367-8db0-2ba1b87bcacf

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_Mem_Col2_adAt_inclE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Splice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
namespace GlobalTheory.Mem.Col2.Splice
theorem _root_.solution {n : ℕ} (g : GL (Fin n) (AfE F E)) (w : HeightOneSpectrum (𝓞 E)) (s : 𝓞 E) (x : Sp E n)
    (i : Fin n) : adAt F w (pullV g (s • x) i) = algebraMap E _ (algebraMap (𝓞 E) E s) * adAt F w (pullV g x i) := by
  have e := Formalism.L2.Col.pullV_osmul g s x i
  have e' : pullV g (s • x) i = Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 E) E s) * pullV g x i := e
  rw [e', map_mul, adAt_inclE]
end GlobalTheory.Mem.Col2.Splice
