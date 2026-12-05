-- Prove2me | Theorems.hex_0b.hex_e4.Thm_GlobalTheory_St_G_Proj_frame_expand
-- name    : GlobalTheory.St.G.Proj.frame_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:17:39.689559+00:00
-- url     : https://prove2.me/theorems/0be4637d-f2cf-5b59-bd8a-c3197248c199
-- title:
--   Proj: frame expand
-- statement:
--   The Proj construction uses the frame expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoprimeProjectionAdelicLatticeIntoColumns.lean#L193-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoprimeProjectionAdelicLatticeIntoColumns.lean#L193-L215

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumns
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Proj
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem GlobalTheory.St.G.Proj.frame_expand (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (Q : Matrix (Fin X.B.I.n) (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) X.B.I.E)
    (Qi : Matrix (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) (Fin X.B.I.n) X.B.I.E)
    (hQ : Q * Qi = 1) (hq : ∀ j i, Q i (Sum.inl j) = X.crd (qFr wt j) i)
    (he : ∀ a i, Q i (Sum.inr (Sum.inl a)) = X.eR a i)
    (hf : ∀ a i, Q i (Sum.inr (Sum.inr (Sum.inl a))) = X.fR a i)
    (hz : ∀ i, Q i (Sum.inr (Sum.inr (Sum.inr ()))) = X.zR u i) (y : VA X.B.I) :
    ∃ (w : Fin (D.R.N 0) → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (s t : Fin D.R.rS → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)
      (r : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F),
      y = ∑ j, w j • qA X wt j + (∑ a, s a • incl X.B.I (X.eR a) + (∑ a, t a • incl X.B.I (X.fR a) +
        r • incl X.B.I (X.zR u))) := by sorry
