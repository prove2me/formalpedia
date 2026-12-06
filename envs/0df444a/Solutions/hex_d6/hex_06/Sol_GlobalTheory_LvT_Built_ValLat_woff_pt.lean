-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.woff_pt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:26:18.896262+00:00
-- url     : https://prove2.me/submissions/c5ec3fbb-8043-44e0-90f3-e4a2c27d0993

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_27.hex_a0.Thm_GlobalTheory_LvT_Built_ValLat_delAtr_off
import Theorems.hex_8f.hex_90.Thm_GlobalTheory_LvT_Built_ValLat_mem_woff
import Theorems.hex_17.hex_c4.Thm_GlobalTheory_LvT_Built_ValLat_wl_hom
import Theorems.hex_69.hex_c3.Thm_GlobalTheory_LvT_Built_ValLat_wl_zeta
import Theorems.hex_27.hex_b1.Thm_GlobalTheory_LvT_Inh_resChar_eq_of_mem_plEq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem solution {w : D.what₂.places.Pl} (hw : ¬ OverT B.ch w) (b) (d : (B.I.S i).D b) (y : M.Val) :
    y ∈ woff R w (R.pt b d).1 ↔ y ∈ wl M w ((B.I.S i).Lsh b d) := by
  rw [mem_woff]
  constructor
  · intro h
    have := h 1 b d (by rw [one_smul])
    rwa [inv_one, map_one, Module.End.one_apply] at this
  · intro hy g b' d' h
    obtain ⟨ζ, g', rfl⟩ := R.gen b' g
    rw [mul_smul, ← R.pt_smul] at h
    obtain rfl := R.idx _ _ _ _ _ h
    obtain ⟨k, hk, -, hr⟩ := (R.fst _ _ _ _).1 h
    have hT : ((B.J.T : ℕ) : 𝓞 D.what₂.LL) ∉ (D.plEq w).asIdeal := fun hm =>
      hw (GlobalTheory.LvT.Inh.resChar_eq_of_mem_plEq D w B.hJ.T_prime hm)
    have e1 : (B.I.S i).Lsh b' (k • g' • d') = (B.I.S i).Lsh b' (g' • d') := by
      ext x
      have := (B.hI.step i).lsh_smul b' k (g' • d') x
      rwa [hk, Units.val_one, Matrix.one_mulVec] at this
    have e2 : B.valAt w i ((B.I.S i).Lsh b' (g' • d')) = B.valAt w i ((B.I.S i).Lsh b' d) := by
      rw [← e1, (B.hJ.tied i).Lsh_eq, (B.hJ.tied i).Lsh_eq]
      exact delAtr_off B.emb (B.lam i) ((B.hJ.tied i).ok _ _) ((B.hJ.tied i).ok _ _) sp.T_mem (sp.off_lat _ _ _ hr) hT
    have h1 : y ∈ wl M w ((B.I.S i).Lsh b' (g' • d')) := by
      obtain ⟨F, hF, e⟩ := hy
      exact ⟨F, by rw [e2]; exact hF, e⟩
    have h2 := wl_hom R w b' g'⁻¹ _ (wl_zeta R w _ ζ⁻¹ h1)
    rwa [inv_smul_smul, ← Module.End.mul_apply, ← map_mul, map_inv, map_inv, ← _root_.mul_inv_rev] at h2
