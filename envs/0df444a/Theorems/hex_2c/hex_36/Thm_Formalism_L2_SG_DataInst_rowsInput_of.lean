-- Prove2me | Theorems.hex_2c.hex_36.Thm_Formalism_L2_SG_DataInst_rowsInput_of
-- name    : Formalism.L2.SG.DataInst.rowsInput_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:00:44.688153+00:00
-- url     : https://prove2.me/theorems/2c36fc15-fa43-5eed-ae37-718e3e66734c
-- title:
--   Data Inst: rows Input of
-- statement:
--   The Data Inst construction uses the rows Input of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/DataInst.lean#L261-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/DataInst.lean#L261-L275

import Mathlib
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DataInst
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
variable {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
open Formalism.L2.SG.CntLocal Formalism.MainNotions.S.Lat
variable {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.L2.SG.DataInst.rowsInput_of {S : C.HidaSetting D.host.E Wp Wq} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {L : CntLocal.LocSp D M} {u u' : D.what₂.Word}
    (hC : Compat S u u') {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} {ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp]} {nc : ℝ}
    {vR : TermDef.Term D u u' F0 what₂ → ℝ} {κ : TermDef.Term D u u' F0 what₂ → ℕ} {α : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Vt : TB.Pt D.host.E → H}
    (hPSD : RowsPSD S δ M L u u' F0 what₂ ϖ vR κ nc α) (hSum : RowsSum vR κ (nc * α) Vt)
    {P : Type} [Fintype P] (B : S3.MassData P) (hsd : B.supdens = supDens L δ ϖ u u' F0 what₂ / α) (hKV : 0 ≤ B.KV)
    (h4 : ∀ Mb : ℝ, (∀ R : Finset ℕ, ∑ ρ ∈ R, ‖∑' p, rowVec vR κ (nc * α) ρ p • Vt p‖ ^ 2 ≤ Mb) →
      B.c0 * B.c0' * B.KV ≤ B.n0c * Mb) :
    PB.RowsInput (dOf S δ M u u') (supDens L δ ϖ u u' F0 what₂ / α) Vt (rowVec vR κ (nc * α)) B := by sorry
