-- Prove2me | Theorems.hex_05.hex_f9.Thm_DynApproxIdx_Main_static_errata_root_image
-- name    : DynApproxIdx.Main.static_errata_root_image
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T11:04:45.952126+00:00
-- url     : https://prove2.me/theorems/05f98acc-cc0f-5d52-91d8-fe4182fb601e
-- title:
--   Native root image and prefix of the exact static answer
-- statement:
--   For every valid dictionary and positive error budget within the logarithmic bound, fit the terminal table and root rank tree into the target word model with width factor 18. From the functional image the native root stage preserves the table and emits exactly a prefix of the verified complete interval answer. This leaves timed preprocessing and the remaining recursive branches open.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_0d.hex_4e.Def_DynApproxIdx_Main_StaticRootImage
open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynApproxIdx.Main.ErrataDivergence (Word)
open DynBrooks (Config)

theorem DynApproxIdx.Main.static_errata_root_image :
  ∀ (P : OracleProgram) (b exit : ℕ), placed P b (rootCode b exit) →
  ∀ (N alphabet k w : ℕ) (edit : Bool) (corpus : Corpus) (db : Dictionary),
    Valid N alphabet corpus db → k+1 ≤ Nat.log 2 N →
    18 * Nat.clog 2 (N+alphabet+3) ≤ w →
    let xs := entries corpus db
    let lab := Fast.labels edit (k+1) xs
    (∀ r p : Word, LayerOutput edit (k+1) r p corpus db lab (Fast.intervalsFor edit (k+1) p xs)) ∧
    ∃ h, (db = [] ∧ h = 0 ∨ ∃ i, (i,h) ∈ db) ∧
      ∀ q < corpus.size, ∀ x : Config w, let v := invocation x b lab xs q h
        terminalTable v = lab ∧
        ∃ y, Sends P corpus rootKeep v y (9*Fast.depth db.length+32)
          (encode (Fast.primary xs (wordAt corpus q))) ∧ y.pc = exit ∧ terminalTable y = lab ∧
          Fast.primary xs (wordAt corpus q) <+: Fast.intervalsFor edit (k+1) (wordAt corpus q) xs := by sorry
