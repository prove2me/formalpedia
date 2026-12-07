-- Prove2me | solution 1 for GlobalTheory.DefiniteStab.gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:55:17.860469+00:00
-- url     : https://prove2.me/submissions/035debc1-08c6-4e18-9a5d-ef86d01e37c6

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
open GlobalTheory GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DefiniteStab
theorem _root_.solution {n : ℕ} (X : Spc F E n) {a : AF F} (h0 : evI F a = 0) (ha : a ∈ intFin F) {x : Fin n → E}
    (hx : x ∈ X.L) : a • incV F x ∈ latHat X :=
  AddSubgroup.subset_closure ⟨a, h0, ha, x, hx, rfl⟩
end GlobalTheory.DefiniteStab
