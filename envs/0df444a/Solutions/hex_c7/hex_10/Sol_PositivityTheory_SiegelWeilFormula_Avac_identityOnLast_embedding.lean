-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.identityOnLast_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:32:37.305973+00:00
-- url     : https://prove2.me/submissions/1f428b46-969c-40c4-8ca1-e8e3ae287162

import Definitions.hex_e6.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaCut
import Definitions.hex_71.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IdentityOnLastEmbedding
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
local notation:70 X:70 " ⬝ " Y:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid X Y
namespace PositivityTheory.SiegelWeilFormula.Avac
theorem _root_.solution {d : SD σ} (L : LD d) (g : L.sd.G) : IdentityOnLastRowsCols L.i₀ (inFrame d.b (L.j g)) := fun u hu v => L.j_out g u hu v
end PositivityTheory.SiegelWeilFormula.Avac
