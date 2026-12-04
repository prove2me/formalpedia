-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam3.side_well_formed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:19:14.751662+00:00
-- url     : https://prove2.me/submissions/2f5edef1-e635-4dda-b638-eeea86570659

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_a2.hex_df.Thm_Formalism_L2_DIV_InertDat3_diffAt_of_mem_ixFin3
import Theorems.hex_06.hex_2d.Thm_Formalism_L2_DIV_InertDat3_inert_parts_independent
import Theorems.hex_45.hex_5f.Thm_Formalism_L2_DIV_InertDat3_inert_parts_span_top
import Theorems.hex_12.hex_8d.Thm_Formalism_L2_DIV_DefFam3_stable3_rows
import Theorems.hex_ca.hex_9e.Thm_Formalism_L2_DIV_DefFam3_sameTypes_base3
import Theorems.hex_55.hex_df.Thm_Formalism_L2_Col_eigSum_mono
import Theorems.hex_19.hex_f2.Thm_Formalism_L2_DIV_BlockDat_HV_pos
import Theorems.hex_7b.hex_2f.Thm_Formalism_L2_DIV_BlockDat_HV_rat
import Theorems.hex_af.hex_03.Thm_Formalism_L2_DIV_BlockDat_Lam_lat
import Theorems.hex_3a.hex_3a.Thm_Formalism_L2_DIV_BlockDat_Mt_lat
import Theorems.hex_53.hex_65.Thm_Formalism_L2_DIV_BlockDat_Pq_surj
import Theorems.hex_bf.hex_db.Thm_Formalism_L2_DIV_BlockDat_Tl_lat
import Theorems.hex_3e.hex_c8.Thm_Formalism_L2_DIV_BlockDat_XQ_herm
import Theorems.hex_74.hex_0b.Thm_Formalism_L2_DIV_BlockDat_XQ_quot
import Theorems.hex_4a.hex_b2.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_mono
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_L2_DIV_isCMSub_cmMax__3b92c5b81347


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)
namespace Formalism.L2.DIV.DefFam3
theorem _root_.solution {s : ℕ} (h : F3.Ok3 s) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub F3.amb3) (hst : Zs.Stable)
    (hin : Zs.InBlock) (hsep : F3.TypesSep3) : (F3.side3 P ψ Zs).WF where
  cm := isCMSub_cmMax' K
  conj := h.ok2.conj
  HV_rat t := BlockDat.HV_rat (ℓ := F3.F.lvl P ψ) h.ok2.conj (h.ok2.what₂ t) h.ok2.irr
  HV_pos t := BlockDat.HV_pos (ℓ := F3.F.lvl P ψ) h.ok2.conj (h.ok2.what₂ t) h.ok2.irr
  Mt_lat t := BlockDat.Mt_lat (ℓ := F3.F.lvl P ψ) h.ok2.conj (h.ok2.what₂ t) h.ok2.irr
  Pq_surj t := BlockDat.Pq_surj (ℓ := F3.F.lvl P ψ) (Z := Zs.Z t) h.ok2.conj (h.ok2.what₂ t) h.ok2.irr
  XQ_quot t := BlockDat.XQ_quot (ℓ := F3.F.lvl P ψ) (Z := Zs.Z t) h.ok2.conj (h.ok2.what₂ t) h.ok2.irr
  Lam_lat t := BlockDat.Lam_lat (ℓ := F3.F.lvl P ψ) (Z := Zs.Z t) h.ok2.conj (h.ok2.what₂ t) h.ok2.irr
  Qp_indep := (F3.RI F3.F.μ0).inert_parts_independent (F3.F.lvl P ψ) (Zs.Z F3.F.μ0) (h.what₂ F3.F.μ0).comm
    (fun p : F3.base3.Ix => p.1)
    fun p p' hpp => (F3.RI F3.F.μ0).diffAt_of_mem_ixFin3 p.2 p'.2 fun e => hpp (Subtype.ext e)
  Qp_top := (F3.RI F3.F.μ0).inert_parts_span_top (F3.F.lvl P ψ) (Zs.Z F3.F.μ0) h.ok2.conj (h.ok2.what₂ F3.F.μ0)
    (h.what₂ F3.F.μ0) h.ok2.irr (stable3_rows hst F3.F.μ0) (fun p : F3.base3.Ix => p.1)
    (fun p p' hpp => (F3.RI F3.F.μ0).diffAt_of_mem_ixFin3 p.2 p'.2 fun e => hpp (Subtype.ext e))
    ((F3.sameTypes_base3 h P ψ hin).trans ((F3.F.R F3.F.μ0).good_part_coordinates_mono _
      (Col.eigSum_mono fun _ ⟨p, hp, hx⟩ => ⟨⟨p, hp⟩, hx⟩)))
  XT_herm j t := BlockDat.XQ_herm (ℓ := F3.F.lvlA P ψ) (Z := Zs.Zl j t) h.ok2.conj (h.ok2.lifts j t) h.ok2.irr
  Tl_lat j t := BlockDat.Tl_lat (ℓ := F3.F.lvlA P ψ) (Z := Zs.Zl j t) h.ok2.conj (h.ok2.lifts j t) h.ok2.irr
  Zp_indep j := (F3.LI j F3.F.μ0).inert_parts_independent (F3.F.lvlA P ψ) (Zs.Zl j F3.F.μ0) (h.lifts j F3.F.μ0).comm
    (fun p : F3.base3.Ix => F3.tr3 j p.1) fun p p' hpp => hsep p.1 p.2 p'.1 p'.2 (fun e => hpp (Subtype.ext e)) j
end Formalism.L2.DIV.DefFam3
