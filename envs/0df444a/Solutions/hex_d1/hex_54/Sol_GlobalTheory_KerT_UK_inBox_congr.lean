-- Prove2me | solution 1 for GlobalTheory.KerT.UK.inBox_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:25.165968+00:00
-- url     : https://prove2.me/submissions/e3d3f2fa-3068-4d2a-ae43-43036a04c222

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E]
namespace GlobalTheory.KerT.UK
theorem _root_.solution {K : Type} [Field K] {SB : Finset (HeightOneSpectrum (𝓞 E))} {cA cB : ℕ} {N M : Submodule (𝓞 E) (Sp E a)}
    {N' M' : Submodule (𝓞 E) (Sp E b)} {Ξ₀ : HomE E a b → K} (h₀ : InBox SB cA cB N N' Ξ₀)
    (h : ∀ Q ∈ SB, localization₂ Q.asIdeal N = localization₂ Q.asIdeal M) (h' : ∀ Q ∈ SB, localization₂ Q.asIdeal N' = localization₂ Q.asIdeal M') :
    InBox SB cA cB M M' Ξ₀ := by
  have e : homAt SB M M' = homAt SB N N' := by
    ext x
    refine forall₂_congr fun Q hQ => ?_
    rw [h Q hQ, h' Q hQ]
  unfold InBox at h₀ ⊢
  rwa [e]
end GlobalTheory.KerT.UK
