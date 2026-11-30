-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.exists_latInst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:32:35.977161+00:00
-- url     : https://prove2.me/submissions/0c999a54-22f5-4d3a-b730-2b48ae6cb58d

import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
import Theorems.hex_94.hex_42.Thm_Formalism_MainNotions_Inhab_recB_M
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_54.Thm_Formalism_MainNotions_Inhab_LatHyp_latTied
import Theorems.hex_ff.hex_0d.Thm_Formalism_MainNotions_Inhab_sizeDataLat_of_M_bot
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.BasicNotions.Examples₂
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (sc : Scale) (eOf : ℕ → ℕ)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {L : SizeData₂ (recB D h0 sc eOf)} (X : G.Inst (recB D h0 sc eOf) L) (K : G.Consts) (hbs : X.bs = bsA)
    (hsc : L.sc = sc)
    (hf : ∀ j ∈ SizeData₂.lifts (recB D h0 sc eOf), ∀ (τ : (recB D h0 sc eOf).what₂.Tau) (z : Bool × G.HH (recB D h0 sc eOf)),
      ((recB D h0 sc eOf).eTau τ : (recB D h0 sc eOf).R.GG) = G.plGG (recB D h0 sc eOf) z →
        G.fill X (G.bL L) j z = wj (recB D h0 sc eOf) j τ)
    (hl : ∀ u w, L.lenMN u w = 0)
    (c : ℕ) (c_le : (c : ℝ) ≤ G.cG L) (hcl : L.Sc + (((recB D h0 sc eOf).R.k : ℝ) - 1) / 2 ≤ c)
    (hoff : ∀ u τ, ((recB D h0 sc eOf).eTau τ : (recB D h0 sc eOf).R.GG) ∉ (recB D h0 sc eOf).host.topPlaces →
      ∀ i : Fin (recB D h0 sc eOf).R.k,
        |((((recB D h0 sc eOf).hcW u τ).u i : ℚ) : ℝ) - ((((recB D h0 sc eOf).R.k : ℝ) - 1) / 2 - (i.1 : ℝ))| ≤ c)
    (hw1 : ∀ τ, (c : ℝ) ≤ wj (recB D h0 sc eOf) 1 τ - G.kaJ (recB D h0 sc eOf) 1) :
    ∃ Y : G.LatInst (recB D h0 sc eOf), G.LatTied (tiesB D h0 sc eOf) X Y ∧ ∀ w, G.LatticeLengthsAtPlace X Y K w :=
  ⟨(latHypOf (tiesB D h0 sc eOf) X (posHypB D h0 sc eOf X hbs hsc) c c_le hcl hoff hw1).latInst,
    (latHypOf (tiesB D h0 sc eOf) X (posHypB D h0 sc eOf X hbs hsc) c c_le hcl hoff hw1).latTied hf,
    fun w => sizeDataLat_of_M_bot X _ K (recB_M D h0 sc eOf) hl w⟩
end Formalism.MainNotions.Inhab
