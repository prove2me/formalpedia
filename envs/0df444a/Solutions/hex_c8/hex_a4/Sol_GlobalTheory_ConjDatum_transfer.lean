-- Prove2me | solution 1 for GlobalTheory.ConjDatum.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:50:28.379376+00:00
-- url     : https://prove2.me/submissions/0541f165-48dd-4bf6-87f2-99bc047f0650

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_da.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelFourierTransformAutAndHomogeneous
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ce.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjFourierCoefficientsConjugateTuples
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConjDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.ConjDatum
theorem _root_.solution {d d' : DeltaDat Xo c n} {cx : Rul d.Xo₂ d.c₂} (hd : d' = { d with cδ := cx })
    (P : ∀ N : Submodule (𝓞 E) Dw.La, ((Fin n → Dw.La ⧸ N) → c.F) → Prop) (φ' : (Fin n → LevQc Dw d'.l₂) → c.F)
    (hP : P (Mfr d'.l₂ • ⊤) φ') {Cl : Type} (w' : Cl → (Fin n → LevQ Dw d'.l₂) → c.F)
    (hw : ∀ k q, d'.eF (w' k q) = phiHat d'.c₂ (fun x => d'.eF (φ' x)) q) :
    ∃ (φ : (Fin n → LevQc Dw d.l₂) → c.F) (w : Cl → (Fin n → LevQ Dw d.l₂) → c.F), P (Mfr d.l₂ • ⊤) φ ∧
      (∀ k, HEq (w k) (w' k)) ∧ ∀ k q, d.eF (w k q) = phiHat d.c₂ (fun x => d.eF (φ x)) q := by
  subst hd
  exact ⟨φ', w', hP, fun _ => HEq.rfl, hw⟩
end GlobalTheory.ConjDatum
