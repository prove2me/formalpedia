-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.rk_eq_of_commens
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T04:01:59.523867+00:00
-- url     : https://prove2.me/submissions/75f7f78c-e103-402f-8057-bd02b79671f8

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_2a.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_span_eq_of_commens
import Theorems.hex_f3.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_itD_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem solution (hτ : TauNat L) (hC : Commens L) (hNI : ∀ u, L.NuLat u ≤ itD L u) (u : D.what₂.Word) :
    rkK (L.NuLat u) = rkK (DV.MramL D u) := by
  obtain ⟨c, hc, hcM⟩ := (hC u).2
  unfold rkK
  rw [Formalism.L2.GlobalTheoryTheory.FamRec.span_eq_of_commens (le_trans (hNI u) (Formalism.L2.GlobalTheoryTheory.FamRec.itD_le L hτ u)) hc hcM]
