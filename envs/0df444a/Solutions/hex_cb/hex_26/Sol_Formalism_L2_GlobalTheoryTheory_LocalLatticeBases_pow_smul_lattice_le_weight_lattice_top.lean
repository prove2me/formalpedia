-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.pow_smul_lattice_le_weight_lattice_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:23:04.648173+00:00
-- url     : https://prove2.me/submissions/6ab201a7-6577-477b-addd-5d28c3d2c8e0

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_fc.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weight_shift_level_zero_eq
import Theorems.hex_90.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_pow_smul_lattice_le_weight_lattice
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ff.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_emb_tpow_smul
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : FormsTied D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (hs : (D.fm u).seenP w = true)
    (v : (D.mem u).A.vT) (h : 0 ≤ (D.fm u).bTop ((D.fm u).tauOf w v)) :
    tL D u w ((D.fm u).bTop ((D.fm u).tauOf w v)) ((D.fm u).S 0 w) ≤ (D.fm u).Bw 0 w v := by
  intro y hy
  obtain ⟨x, hx, he⟩ := hy
  have hbt : (D.fm u).bTop ((D.fm u).tauOf w v) = -((D.fm u).lam 0 ((D.fm u).tauOf w v)).detShift := rfl
  have hb : (D.fm u).bTop ((D.fm u).tauOf w v) = (((D.fm u).bTop ((D.fm u).tauOf w v)).toNat : ℤ) :=
    (Int.toNat_of_nonneg h).symm
  have key := pow_smul_lattice_le_weight_lattice D u Tt w hw hs v 0 (Nat.zero_le _) ((D.fm u).bTop ((D.fm u).tauOf w v)).toNat
    (by rw [weight_shift_level_zero_eq, ← hb, hbt]; omega) x hx
  have hy : y = ((D.mem u).A.T : D.what₂.LL) ^ ((D.fm u).bTop ((D.fm u).tauOf w v)).toNat • x := by
    apply (D.fm u).emb_inj 0
    rw [he, emb_tpow_smul, LinearMap.smul_apply, LinearMap.id_apply]
    conv_lhs => rw [hb]
    rw [zpow_natCast]; rfl
  rw [hy]; exact key
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
