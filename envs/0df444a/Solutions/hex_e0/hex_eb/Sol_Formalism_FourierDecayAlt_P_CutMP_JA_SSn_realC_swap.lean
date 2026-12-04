-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.realC_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:27.452885+00:00
-- url     : https://prove2.me/submissions/6155fb76-589e-4c08-952b-fe9bd06d8fae

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Theorems.hex_6e.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_fibMat_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
theorem _root_.solution {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))}
    {v : Fin S.f} {e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {Bg : ℝ} {c ca : Coef S v}
    {V : M.Ty (D.parOf S v) → M.Ty (D.parOf S v) → Qp (D.parOf S v).r (D.parOf S v).TT → ℂ}
    (h : RealC S T v e Bg c ca V) : RealC S T v e Bg ca c fun ρ π q => conj (V π ρ q) := by
  obtain ⟨hadj, hc, hca, he, hea, hb, hba, hV⟩ := h
  refine ⟨fun x A B' => ?_, hca, hc, hea, he, hba, hb, fibMat_adj hadj hV⟩
  unfold B.hsInner
  have h1 := hadj x B' A
  unfold B.hsInner at h1
  rw [← inner_conj_symm (B.hsVec B'), ← h1, inner_conj_symm]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
