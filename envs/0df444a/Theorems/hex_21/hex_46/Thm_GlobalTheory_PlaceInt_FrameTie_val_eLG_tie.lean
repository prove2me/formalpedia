-- Prove2me | Theorems.hex_21.hex_46.Thm_GlobalTheory_PlaceInt_FrameTie_val_eLG_tie
-- name    : GlobalTheory.PlaceInt.FrameTie.val_eLG_tie
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:00:14.877249+00:00
-- url     : https://prove2.me/theorems/2146cd60-de52-5fc2-843f-427ab8b74b03
-- title:
--   Frame Tie: val e LG tie
-- statement:
--   The Frame Tie construction uses the val e LG tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FrameTieHolds.lean#L58-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FrameTieHolds.lean#L58-L91

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_c6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginIffPullback
import Definitions.hex_19.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginBaseChange
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FrameTieHolds
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.FrameTie
open GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.PlaceInt.FrameTie.val_eLG_tie {X0 X1 : Scheme.{0}} (t : SAB H X0) (t' : SAB H X1) {S S' : Type} [CommRing S] [CommRing S']
    (x0 : Sp S ⟶ X0) (x1 : Sp S' ⟶ X1) (d : ℕ) (x : ∀ m, jOG x0 d m 1 ⟶ t.G) (x' : ∀ m, jOG x1 d m 1 ⟶ t'.G)
    (act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S) (act' : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S')
    (e : ∀ m, FrTyG t x0 d x m) (e' : ∀ m, FrTyG t' x1 d x' m) (wP : PrimTyG t) (wP' : PrimTyG t')
    (φ : t'.G.left ⟶ t.G.left) (w : LB.Iso t'.PP.L (t.PP.L.pull φ)) (m : ℕ)
    (ha : x' m ≫ t'.act.act H.w0 =
      Formalism.L2.Pj.homAt x1 (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (act' H.w0 p.2)) ≫ x' m)
    (c : LB.Gen (LB.LinComb t.PP.L (fun J => cφG t' ![jptG t' x1 d x' m (0 : Fin 2),
      jptG t' x1 d x' m (1 : Fin 2)] J ≫ φ) (cε 2)))
    (hc : LB.Gen.Maps (LB.linCombIso w (cφG t' ![jptG t' x1 d x' m (0 : Fin 2),
      jptG t' x1 d x' m (1 : Fin 2)]) (cε 2)) (e' m) (flatGen t.PP.L φ _ _ c))
    (cP : LB.Gen (LB.LinComb t.PP.L (fun k => primφ t' k ≫ φ) primε))
    (hP₁ : LB.Gen.Corr t.PP.L _ _ _ _ cP (LB.pullGen t.PP.L _ _ wP φ))
    (hP₂ : LB.Gen.Maps (LB.linCombIso w (primφ t') primε) wP' (flatGen t.PP.L φ _ _ cP))
    {Z : Scheme.{0}} (r : Z ⟶ (jOG x1 d m 1).left) (s : Z ⟶ (jOG x0 d m 1).left) (z : Z)
    {J : (Z ⟶ t.G.left) → t.PP.L.ι} {J' : (Z ⟶ t'.G.left) → t'.PP.L.ι} (hJ : Good t.PP.L z J)
    (hJ' : Good t'.PP.L z J') (hx : s ≫ (x m).left = (r ≫ (x' m).left) ≫ φ)
    (he : val (φ := cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)]) (ε := cε 2) (e m)
        (s ≫ (Formalism.L2.Pj.homAt x0 (sL m (act H.w0))).left) z J =
      val c (r ≫ (Formalism.L2.Pj.homAt x1 (sL m (act' H.w0))).left) z J) :
    val (eLG t x0 d x act e wP m) s z J =
      Geo.Tor.gw w (r ≫ (x' m).left) z (J ((r ≫ (x' m).left) ≫ φ)) (J' (r ≫ (x' m).left)) *
        val (eLG t' x1 d x' act' e' wP' m) r z J' := by sorry
