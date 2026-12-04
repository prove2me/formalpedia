-- Prove2me | Theorems.hex_44.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutSE_Comp0_comp_bound_loc
-- name    : Formalism.FourierDecayAlt.P.CutSE.Comp0.comp_bound_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:12:13.242861+00:00
-- url     : https://prove2.me/theorems/44e0e8bd-07d0-5f84-bcf0-28aeeb861013
-- title:
--   Comp0: comp bound loc
-- statement:
--   The Comp0 construction uses the comp bound loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L139-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L139-L194

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutSE.Comp0
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutSE.Comp0.comp_bound_loc (D : B.RealPlaceData k r Wp Wq) {a b : B.Mat k r → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp))}
    (ha : B.CkOn ⊤ (B.GPos D) a) (hb : B.CkOn ⊤ (B.GPos D) b) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (Ca Cb da db : ℝ)
    (hCa : ∀ u v : List (B.Mat k r), (∀ X ∈ u, B.unitLie k r X) → (∀ X ∈ v, B.unitLie k r X) →
      u.length + v.length ≤ m → ∀ g ∈ B.GV k r, ε ≤ Gf k r D.z D.z' g → ‖B.dLR u v a g‖ ≤ Ca * B.gN g ^ da)
    (hCb : ∀ u v : List (B.Mat k r), (∀ X ∈ u, B.unitLie k r X) → (∀ X ∈ v, B.unitLie k r X) →
      u.length + v.length ≤ m → ∀ g ∈ B.GV k r, ε ≤ Gf k r D.z D.z' g → ‖B.dLR u v b g‖ ≤ Cb * B.gN g ^ db)
    (u v : List (B.Mat k r)) (hu : ∀ X ∈ u, B.unitLie k r X) (hv : ∀ X ∈ v, B.unitLie k r X)
    (hl : u.length + v.length ≤ m) (g : B.Mat k r) (hg : g ∈ B.GV k r) (hgε : ε ≤ Gf k r D.z D.z' g) :
    ‖B.dLR u v (fun x => (a x).comp (b x)) g‖ ≤
      2 ^ m * ‖CutBP.lcomp (Wp := Wp) (Wq := Wq)‖ * max Ca 0 * max Cb 0 * B.gN g ^ (da + db) := by sorry
