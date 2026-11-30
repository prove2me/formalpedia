-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar.xiAbsModels_of_pins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:19:40.769456+00:00
-- url     : https://prove2.me/submissions/f7fc9626-30b4-4714-b143-a81f149d7e55

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_19.hex_8a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegrableOnIntegrand
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ConjugateFieldNorm
import Theorems.hex_d5.hex_f8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugateFieldNorm_CorePar_norm_embedding_hostFormConstant_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F E]
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar
variable {F} {R : Nums E} (Q : CorePar F R)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar
theorem _root_.solution (h : Q.Pins) : Q.XiAbsModels := by
  intro j σ hσ k τ
  obtain ⟨_, gk, x0, th, _, h2, _⟩ := ((h.2 j).2 σ hσ).1
  rw [(h2 k).2.1, map_neg, norm_neg, norm_embedding_hostFormConstant_eq]
end GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar
