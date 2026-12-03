-- Prove2me | Theorems.hex_10.hex_bd.Thm_Formalism_L2_G_Model_tens_Le
-- name    : Formalism.L2.G.Model.tens_Le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:33:25.095907+00:00
-- url     : https://prove2.me/theorems/10bd0a39-d1d3-544b-98ec-7937d099b2df
-- title:
--   Model: tens Le
-- statement:
--   The Model construction uses the tens Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterWtAnti.lean#L63-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterWtAnti.lean#L63-L85

import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
import Definitions.hex_77.hex_79.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_EdgePlane
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det H0_eq_twisted_nabla la_indep)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.L2.G.Model.tens_Le [Fact p.Prime] (h : HidaSetting p n' W Qq O Kf ι σ j w) (φ : WF p n' ≃+* W) (m r : ℕ) (vec : S → Bool)
    (d : S → ℕ) (pos : S → Fin n') (hmat : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit hmat.det)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')) (hg : IsGLW g) (e : Edge W Qq (m + 1))
    (he : IsEdgeBasis p r e (hmat * ((matQ φ g)⁻¹).transpose)) :
    tensorLat O Kf (fun x => H0 O m (letterWt m (d x) (vec x)) (LeAt p ι σ w (pos x).val e)) =
      tensorLat O Kf (fun x => nablaLTw O Kf m (letterWt m (d x) (vec x)) (Mx ι σ w φ r pos hmat g x)) := by sorry
