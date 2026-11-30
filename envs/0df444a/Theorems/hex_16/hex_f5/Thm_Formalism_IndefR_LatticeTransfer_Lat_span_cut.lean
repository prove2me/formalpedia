-- Prove2me | Theorems.hex_16.hex_f5.Thm_Formalism_IndefR_LatticeTransfer_Lat_span_cut
-- name    : Formalism.IndefR.LatticeTransfer.Lat.span_cut
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:17:11.677248+00:00
-- url     : https://prove2.me/theorems/16f597f6-b1d0-48a4-8384-0c12d915bc6b
-- title:
--   Lat: span cut
-- statement:
--   The Lat construction uses the span cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemSpanOfSmulMem.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemSpanOfSmulMem.lean#L43-L55

import Mathlib
import Definitions.hex_90.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_AllPartsTransfer
import Definitions.hex_f9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_MemSpanOfSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.LatticeTransfer Formalism.IndefR.LatticeTransfer.Lat
open Formalism.IndefR.TransferLatticeStatement Formalism.HN Formalism.IndefR.LatticeTransfer
variable {K : Type} [Field K] [NumberField K]
  {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem Formalism.IndefR.LatticeTransfer.Lat.span_cut {A : Submodule (𝓞 K) V} (hA : Submodule.span K (A : Set V) = ⊤)
    (p : V →ₗ[K] V) : Submodule.span K (cut A p : Set V) = LinearMap.range p := by sorry
