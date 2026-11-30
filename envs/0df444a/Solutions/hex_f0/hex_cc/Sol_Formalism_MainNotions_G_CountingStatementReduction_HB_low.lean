-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.HB_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:58:01.327877+00:00
-- url     : https://prove2.me/submissions/049f3934-ee63-4295-a8a2-934dd747e68e

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_90.hex_ad.Thm_Formalism_MainNotions_G_CountingStatementReduction_lowM_lower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]
variable {r : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {n : ℕ} {c : ℤ} {ka : Fin n → ℤ} {f : GLCoord O (n + 1)} (hf : f ∈ HB O n c ka) (γ : Aˣ)
    (v : Fin n → A) (b' : Matrix (Fin n) (Fin n) A) (u' : Fin n → Aˣ) (hlow : ∀ i j, i < j → b' i j = 0)
    (hdiag : ∀ i, b' i i = u' i) (W : Fin n → A) (Dm : Matrix (Fin n) (Fin n) A)
    (h2 : IsUnit (aeval (fun x : Fin (n + 1) × Fin (n + 1) => blk W Dm x.1 x.2) (genMat O (n + 1)).det))
    (h1 : IsUnit (aeval (fun x : Fin (n + 1) × Fin (n + 1) => (lowM (γ : A) v b' * blk W Dm) x.1 x.2)
      (genMat O (n + 1)).det)) :
    evalG (R := O) (lowM (γ : A) v b' * blk W Dm) h1 f =
      ((γ ^ c * ∏ i, u' i ^ ka i : Aˣ) : A) * evalG (R := O) (blk W Dm) h2 f := by
  have h := hf A (lowM (γ : A) v b') (blk W Dm) (Fin.cases γ u') h2 h1 (lowM_lower _ _ _ hlow)
    (by intro i; refine Fin.cases rfl (fun i' => ?_) i; exact hdiag i')
  exact h
end Formalism.MainNotions.G.CountingStatementReduction
