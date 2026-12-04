-- Prove2me | solution 1 for Formalism.L2.G.chi_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:46:00.010631+00:00
-- url     : https://prove2.me/submissions/67689c91-1384-4060-a678-32cf36ca4209

import Definitions.hex_f1.hex_9d.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsi
import Definitions.hex_c1.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_FullTiedCBase
import Definitions.hex_64.hex_30.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsiC
import Theorems.hex_3a.hex_09.Thm_Formalism_L2_G_levTieOf_yG
import Theorems.hex_a8.hex_39.Thm_Formalism_L2_G_levTieOf_gamI
import Theorems.hex_83.hex_53.Thm_Formalism_L2_G_gamToUp_val
import Theorems.hex_bb.hex_fa.Thm_Formalism_L2_G_chi_rec
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
variable (D : D7) (sc : Scale) (Ce : ℝ)
  (Lc : ∀ u, ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
  (I : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
    LocId (Lc u) (D.what₂.places.resChar w) (nOrb (zH D.R.toFrame (hP D (D.what₂.places.resChar w))))
      (WQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)))
      (QQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w))))
  (ψ : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
    Formalism.L2.Herm.awayFrom₂ (Lc u) (D.what₂.places.resChar w) →* (ORec D w (nFr D (D.what₂.places.resChar w)))ˣ)
  (hd : ∀ u w h, ((packC D Lc I ψ u w h).gat (rSc sc D.R.k (D.what₂.places.resChar w))
    (epSc D.R sc Ce (D.what₂.places.resChar w))).d = Module.finrank ℂ (D.mem u).A.Mu0)
set_option maxHeartbeats 8000000
namespace Formalism.L2.G
theorem _root_.solution (H0 : Formalism.L2.Herm.Herm0 (recC D sc Ce Lc I ψ hd)) (hL : ∀ u, H0.lev0 u = Lc u)
    (T : ∀ u : D.what₂.Word, Forms0 (recC D sc Ce Lc I ψ hd) u)
    (B : GL (Fin D.R.k) D.host.E) (hBs : Cmp.StdB (recC D sc Ce Lc I ψ hd) B)
    (hB : ∀ u w hg (w' : HeightOneSpectrum (𝓞 D.host.F)) (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal),
      (I u w hg).fr w' h = bc (((RingHom.fst _ _).comp ((I u w hg).spl w' h).toRingHom).comp
        (inclE (F := D.host.F) (w'.adicCompletion D.host.F))) B)
    (hψ : ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      PsiTied (LL := D.what₂.LL) (O := ORec D w (nFr D (D.what₂.places.resChar w)))
        (Kf := KfRec D w (nFr D (D.what₂.places.resChar w)))
        ((T u).cls0).lev (Lc u) (D.what₂.places.resChar w) (rank_eq_first_level D.R) D.what₂.embLL
        ((cmpInC D sc Ce Lc I ψ hd H0 hL B hBs hB).embW u w hg) (ψ u w hg)) :
    ChiClause T (cmpInC D sc Ce Lc I ψ hd H0 hL B hBs hB) := by
  intro u w hg i γ κ hκ
  refine chi_rec (hermitianLevelZeroOfRecursion D sc Ce Lc I ψ hd H0 hL) T u w hg B _ (Lc u) (hL u) (ψ u w hg) ?_ (hψ u w hg) i γ κ hκ
  intro i γ a ha
  have e1 : ((hermitianLevelZeroOfRecursion D sc Ce Lc I ψ hd H0 hL).g u w hg).yG = (levTieG D sc Ce Lc (packC D Lc I ψ) hd u w hg).yG :=
    levTieOf_yG (hL u) _
  have e2 : ((hermitianLevelZeroOfRecursion D sc Ce Lc I ψ hd H0 hL).g u w hg).gamI = (levTieG D sc Ce Lc (packC D Lc I ψ) hd u w hg).gamI :=
    levTieOf_gamI (hL u) _
  rw [e1, e2] at ha
  have e3 : a = gamToUp D.sp.cm.sig D.sp.gram0 (Formalism.L2.Herm.awayFrom₂ (Lc u) (D.what₂.places.resChar w))
      (repP (Lc u) (D.what₂.places.resChar w) i : GL (Fin D.R.k) _) γ :=
    Subtype.ext (ha.trans (gamToUp_val _ _ _ _ γ).symm)
  rw [e3]
  rfl
end Formalism.L2.G
