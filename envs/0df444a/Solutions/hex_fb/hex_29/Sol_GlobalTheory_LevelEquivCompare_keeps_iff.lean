-- Prove2me | solution 1 for GlobalTheory.LevelEquivCompare.keeps_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:31.937147+00:00
-- url     : https://prove2.me/submissions/43fbc84b-2c69-4905-bd68-35bfa8ebb498

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_08.hex_1a.Thm_GlobalTheory_LevelEquivCompare_isBC_rulBC
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_LevelEquivCompare_mem_cusp_of_isBC
import Theorems.hex_34.hex_b6.Thm_GlobalTheory_LevelEquivCompare_mem_cusp_of_isBC_one
import Theorems.hex_46.hex_3f.Thm_GlobalTheory_LevelEquivCompare_actLev_mem_sec
import Theorems.hex_37.hex_4f.Thm_GlobalTheory_FieldBC_actLev_and_actBC
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_FieldBC_rulBC_cusp
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_SecFieldChange_cuspBC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ} {G : Type} [Group G]
  {lev : G → (Dw.La →ₗ[𝓞 D.host.E] Dw.La) × (Dw.La →ₗ[𝓞 D.host.E] Dw.La)}
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution (hL : ActLev (Xo := Xo) c lev) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (g : G)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    (∀ f ∈ cusp Xo c U a n, actLev c lev g f ∈ cusp Xo c U a n) ↔
      ∀ f' ∈ cusp Xo c' (unfBC hle U) a n, actLev c' lev g f' ∈ cusp Xo c' (unfBC hle U) a n := by
  obtain ⟨hL', hB⟩ := actLev_and_actBC D H Dw l Xo c c' hle G lev hL
  constructor
  · intro h f' hf'
    obtain ⟨m, as, fs, hfs, hBC⟩ := GlobalTheory.SecFieldChange.cuspBC_holds hle U a n f' hf'
    exact mem_cusp_of_isBC hle U (actLev_mem_sec hL' g hf'.1) (fun i => h _ (hfs i))
      (hB a n g m as fs f' hf'.1 (fun i => (hfs i).1) hBC)
  · intro h f hf
    have h1 := ((rulBC_cusp _ H Dw l Xo c c' hle r U a n f hf.1).2).2 hf
    exact mem_cusp_of_isBC_one hle U (actLev_mem_sec hL g hf.1) (h _ h1)
      (hB a n g 1 _ _ _ h1.1 (fun _ => hf.1) (isBC_rulBC hle hf.1))
end GlobalTheory.LevelEquivCompare
