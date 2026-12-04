-- Prove2me | solution 1 for GlobalTheory.TopStep.k2top_tilTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:08.477588+00:00
-- url     : https://prove2.me/submissions/ed0f94ed-aec7-4548-a450-2d11ca4277b4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Theorems.hex_00.hex_62.Thm_GlobalTheory_TopStep_frsF_tilTop_g
import Theorems.hex_b0.hex_47.Thm_GlobalTheory_TopStep_frsF_tilTop_Q
import Theorems.hex_86.hex_93.Thm_GlobalTheory_TopStep_XiTop_tilTop
import Theorems.hex_63.hex_dc.Thm_GlobalTheory_TopStep_exists_of_isLiftFr
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2)
variable {Ch sel mu cst}
variable {W}
namespace GlobalTheory.TopStep
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hm : R.m = m2 + 2) (hc : cst.Ok) (H : TilOk Pr sel mu u) {T : ChTh W sel mu u m2}
    (hT : TameFr T.top) (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (d : RowPt Pr R sel mu) :
    topDegreeKTwo W Ch sel mu cst T p Y (tilTop H d) = cp2K W Ch sel mu cst T p Y d := by
  unfold topDegreeKTwo cp2K
  split_ifs with hY
  · have hκ : ∀ P : rowSG Pr sel mu, ∃ κ : GLint X.E (R.N R.m) P.1, redGL _ P.1 κ = 1 ∧
        frsF sel mu (tilTop H d) P = frsT sel mu u d P * κ.1 := fun P => by
      by_cases hP : P.1 ∈ Pr.vGs
      · exact ⟨1, map_one _, (frsF_tilTop_g H d P hP).trans (mul_one _).symm⟩
      · rw [frsF_tilTop_Q H d P hP]
        exact exists_of_isLiftFr (tilFr_isLiftFr H d P) (liftFr_spec (tilQ sel mu u d).2 P)
    choose κ hκ e using hκ
    rw [XiTop_tilTop hX hPr hm hc H p hY, funext e]
    unfold kerOf
    refine congrArg (latSum _ _) (funext fun x => congrArg _ ?_)
    exact hT _ _ _ _ _ _ κ ⟨p.deco.2.lat, p.deco.2.uni⟩ ⟨(tilQ sel mu u d).2.lat, (tilQ sel mu u d).2.uni⟩ hκ
  · rfl
end GlobalTheory.TopStep
