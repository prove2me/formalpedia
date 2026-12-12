-- Prove2me | Theorems.hex_1b.hex_ea.Thm_GlobalTheory_GyLat_latLayer_of_eq
-- name    : GlobalTheory.GyLat.latLayer_of_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:31:03.524304+00:00
-- url     : https://prove2.me/theorems/1bea4337-96b3-51ba-8105-8418466ee134
-- title:
--   Gy Lat: lat Layer of eq
-- statement:
--   The Gy Lat construction uses the lat Layer of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeLayerTrueColumnsSizeFree.lean#L203-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeLayerTrueColumnsSizeFree.lean#L203-L227

import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_cb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeLayerTrueColumnsSizeFree
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GyLat
open Formalism.L2.G Formalism.MainNotions.G Formalism.UG Formalism.FrobeniusOrbits
attribute [local instance] Formalism.BasicNotions.factResChar
set_option maxHeartbeats 4000000

theorem GlobalTheory.GyLat.latLayer_of_eq (sc : Scale) (D : D7) (Gt : GatTies D) (D0 : D7) (Ce : ℝ)
    (Lc : ∀ u, ColLevel D0.R D0.host.F D0.host.E D0.sp D0.host.g (D0.mem u).C (D0.mem u).A (D0.clsLat u))
    (X : ∀ u (w : D0.what₂.places.Pl), GIdx D0.host (D0.mem u).A.T (D0.what₂.places.resChar w) →
      LocPack D0 u (Lc u) (D0.what₂.places.resChar w))
    (hd : ∀ u w h, ((X u w h).gat (rSc sc D0.R.k (D0.what₂.places.resChar w)) (epSc D0.R sc Ce (D0.what₂.places.resChar w))).d =
      Module.finrank ℂ (D0.mem u).A.Mu0)
    (hR : (⟨D, Gt⟩ : Σ D : D7, GatTies D) = ⟨recG D0 sc Ce Lc X hd, gatTiesG D0 sc Ce Lc X hd⟩)
    (c : ℕ) (hcl : ∀ u, CloudBound D u c) :
    ∃ (vOf : ∀ u (v : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar v)),
        HH D → Fin (D.gat u v hg).P.nV)
      (Fl : ∀ u (v : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar v)), Fills (D.gat u v hg)),
      (∀ u v hg, (Fl u v hg).t = D.R.t ∧ (Fl u v hg).mm = D.R.m) ∧
      (∀ u v hg (x : Fin (D.gat u v hg).P.nV) (s : Fin ((D.gat u v hg).P.n' x)), ∀ j ∈ SizeData₂.lifts D,
        ((Fl u v hg).w x j s : ℝ) = wj D j (Gt.gat_pos u v hg ⟨x, s⟩) - kaJ D j) ∧
      ∀ (Lv : ∀ u v hg, Levels (Fl u v hg)) (Ch : ∀ u v hg, Chain (Lv u v hg))
        (Vram : ∀ u v hg, Submodule (D.gat u v hg).O (D.gat u v hg).Fn) (L : SizeData₂ D), L.sc = sc → (c : ℝ) ≤ cG L →
        ∀ Xi : Inst D L, (∀ h t, Xi.bs h t = Formalism.L2.GlobalTheoryTheory.Arith.bsH h t) →
        (D.what₂.places.Pl → ∀ j ∈ SizeData₂.lifts D, ∀ (τ : D.what₂.Tau) (z : Bool × HH D),
          (D.eTau τ : D.R.GG) = plGG D z → fill Xi (bL L) j z = wj D j τ) →
        LatTied Gt Xi ⟨vOf, Fl, Lv, Ch, Vram⟩ := by sorry
