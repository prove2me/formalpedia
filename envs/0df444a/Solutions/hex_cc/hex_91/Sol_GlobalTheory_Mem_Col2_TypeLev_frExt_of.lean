-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.frExt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:43:50.150128+00:00
-- url     : https://prove2.me/submissions/40f7417e-6f0d-46d3-9aa6-64eafce3f201

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemHJsymIffJSymG
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoarseLast
import Definitions.hex_da.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamJsymRead
import Definitions.hex_c4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTopRowSym
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
attribute [local instance] GlobalTheory.Mem.Col2.TypeLev.isEmpty_Q
attribute [local instance] GlobalTheory.Mem.Col2.TypeLev.neZero_top
attribute [local instance] GlobalTheory.Mem.Col2.TypeLev.neZero_rankPred
namespace GlobalTheory.Mem.Col2.TypeLev
theorem _root_.solution {D : D7} (hiX : ∀ x j, iXc D x j = if h : j.1 < D.R.N D.R.m - 1 then x ⟨j.1, h⟩ else 0) (p : D.host.E)
    (G : GLoc D.host.F D.host.E (sigD D) D.host.g) {frm frp} (h3 : ∀ j v h, frp j v h = 1)
    (h4 : ∀ j v h, Units.val (frm j v h) = diagonal fun i : Fin (D.R.N D.R.m) => if i.1 + 1 = D.R.N D.R.m then
      G.phi j v h (inclE (F := D.host.F) (v.adicCompletion D.host.F) p) else 1) :
    FrExtFr (D := D) (fun j => if j.1 + 1 = D.R.N D.R.m then p else 0) G frm frp := by
  refine fun j v h => ⟨fun x b b' hb => ?_, fun x t ht => ?_⟩
  · have hb2 := b.2
    rw [h3, h4, Units.val_one, Matrix.mul_one, Matrix.map_apply, iXm, LinearMap.toMatrix'_apply, hiX, diagonal_apply]
    by_cases hx : x = b'
    · subst hx
      rw [if_pos rfl, if_neg (by omega), dif_pos (hb ▸ hb2), Pi.single_apply, if_pos (Fin.ext hb.symm), map_one]
    · rw [if_neg hx]
      split_ifs with h5
      · rw [Pi.single_apply, if_neg (fun e : (⟨x.1, h5⟩ : Fin _) = b => hx (Fin.ext ((congrArg Fin.val e).trans hb))), map_zero]
      · rw [map_zero]
  · rw [h4, diagonal_apply]
    beta_reduce
    by_cases hx : x = t
    · subst hx
      rw [if_pos rfl, if_pos ht, if_pos ht]
    · rw [if_neg hx, if_neg fun e => hx (Fin.ext (by omega)), map_zero, map_zero]
end GlobalTheory.Mem.Col2.TypeLev
