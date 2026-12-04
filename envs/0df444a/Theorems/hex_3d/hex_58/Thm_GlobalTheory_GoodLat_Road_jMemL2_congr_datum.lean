-- Prove2me | Theorems.hex_3d.hex_58.Thm_GlobalTheory_GoodLat_Road_jMemL2_congr_datum
-- name    : GlobalTheory.GoodLat.Road.jMemL2_congr_datum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:50:25.571004+00:00
-- url     : https://prove2.me/theorems/3d5801bd-59de-5022-bdb1-40a488dcb9cc
-- title:
--   Road: j Mem L2 congr datum
-- statement:
--   The Road construction uses the j Mem L2 congr datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L74-L76

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
variable {D : D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Comp : Type} (V : TH.HSp D)
  {K : Type} [Field K] {C : Type} [AddCommGroup C] [Module K C] (σ : K →+* ℂ)
  {X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data E r} (rd : C →ₛₗ[σ] FDSec X)
  (dict : Formalism.L2.Theta.GA D V → Σ c, ReciprocityTheory.ChartRestriction.G.FD.Frame (X c).Ψ r) (mu : Formalism.L2.Theta.GA D V → ℂ)

theorem GlobalTheory.GoodLat.Road.jMemL2_congr_datum (h : JMemL2 (D := D) V σ rd dict mu) (h' : JMemL2 (D := kapRec D) V σ rd dict mu)
    (hd : L2Definite (D := D) V σ rd dict mu h) : L2Definite (D := kapRec D) V σ rd dict mu h' := by sorry
