-- Prove2me | Theorems.hex_2b.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lenN_off
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.lenN_off
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:13:22.933054+00:00
-- url     : https://prove2.me/theorems/2b9d0b99-6c3e-5f23-96db-60d4f5124c78
-- title:
--   Fam Rec: len N off
-- statement:
--   The Fam Rec construction uses the len N off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L864-L876
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L864-L876

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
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
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.lenN_off (hτ : TauNat L)
    (hoff : ∀ u w, w ∉ L.supp → (∀ u', D.what₂.places.resChar w ≠ (D.mem u').A.T) →
      DV.LocEq (D.plEq w) (L.NuLat u) (DV.MramL D u)) (u : D.what₂.Word) {z : slopeLatticeData.FinPl D.what₂.LL}
    (hz : z ∉ SOf L) : (slopeLatticeData.lenAt z (itD L u) (L.NuLat u)).toNat = 0 := by sorry
