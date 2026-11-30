-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.htY_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:32:36.26447+00:00
-- url     : https://prove2.me/submissions/0befb2a8-9e83-4fa1-9d12-ffc29ab1aa74

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_9d.hex_35.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_rep_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (s : Fin 2 → F) (hs : s ≠ 0) (z : D.Xs) (x : Gf) :
    D.HtY s ((x : Gf ⧸ D.H), z) = D.Ht s z x := by
  obtain ⟨h, hh, e⟩ := rep_mk D x
  simp only [Dat.HtY, Dat.Ht]
  rw [e, hA.lev s hs x h hh]
end UpperTheory.Esk.HeightsOnQuotientLemmas
