-- Prove2me | solution 1 for GlobalTheory.CubCompare.descent_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:31.277865+00:00
-- url     : https://prove2.me/submissions/1f90f08c-7dee-43d1-aa21-9f8b54f58fd4

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
import Theorems.hex_9c.hex_d8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CubicalSymmetricTriv_IsBiextTriv_axes
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}
variable {G H B : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] [GrpObj B] [IsCommMonObj B]
  {i : H ⟶ G} [IsMonHom i] {q : G ⟶ B} [IsMonHom q] {P : CP G} {M : CP B} {w : LB.Iso P.L.L (M.L.L.pull q.left)}
namespace GlobalTheory.CubCompare
theorem _root_.solution {L : RigLB G} {c : CubicalStr G L} {N : RigLB B}
    {v : LB.Iso L.L (N.L.pull (CubeMap.ofHom q).F)} {s s' : LB.Gen (lamOn i L.L)} {σ σ' : LB.Gen (L.L.pull i.left)}
    (hs : IsBiextTriv c i s) (hs' : IsBiextTriv c i s') (hσ : σ.IsGen) (hσ' : σ'.IsGen)
    (h : IsDescent L i s σ q N v) (h' : IsDescent L i s' σ' q N v) : s = s' ∧ σ = σ' := by
  have e : ∀ (T : Over S) (z : T.left) (J), Good L.L z J → ∀ t x,
      lamV s z J t x * trivV σ z J t = lamV s' z J t x * trivV σ' z J t := fun T z J hJ t x => by
    obtain ⟨I, hI⟩ := exists_good_pt N.isLB z
    exact mul_right_cancel (mul_left_cancel
      ((h.equivariant T z J I hJ hI t x).trans (h'.equivariant T z J I hJ hI t x).symm))
  obtain rfl : σ = σ' := gen_eq_of_val L.isLB hσ hσ' fun y J hJ => by
    have := e H y J hJ (𝟙 H) 1
    rw [(hs.axes (T := H) hJ (𝟙 H) 1).2, (hs'.axes (T := H) hJ (𝟙 H) 1).2] at this
    exact mul_left_cancel this
  refine ⟨gen_eq_of_val L.isLB hs.gen hs'.gen fun y J hJ => ?_, rfl⟩
  have := mul_right_cancel (e (H ⊗ G) y J hJ (fst H G) (snd H G))
  rwa [lamV, lamV, lift_fst_snd] at this
end GlobalTheory.CubCompare
