-- Prove2me | Theorems.hex_44.hex_5c.Thm_NUS_CompressionState_projected_departing_classification
-- name    : NUS.CompressionState.projected_departing_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:24:06.736926+00:00
-- url     : https://prove2.me/theorems/445cf3e4-7089-5cac-a3b0-eb9e5c4d503b
-- title:
--   Compression State: projected departing classification
-- statement:
--   The Compression State construction uses the projected departing classification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L718-L728
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L718-L728

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}

theorem NUS.CompressionState.projected_departing_classification (st : CompressionState S P C V)
    {i j : V} (hij : i ≠ j) {t : Sym2 (Fin n)}
    (ht : t ∈ MinimalNUS.rectangle (st.blocks.block i) (st.blocks.block j))
    (hout : P.μ t ∉ MinimalNUS.rectangle (st.blocks.block i) (st.blocks.block j)) :
    IsUnitRelation (fun v => st.projectedRow t (Sum.inr v)) ∨
      IsEasyDeparture i j (liveLabels st.blocks (P.μ t)) ∨
      IsProperDeparture i j (liveLabels st.blocks (P.μ t)) := by sorry
