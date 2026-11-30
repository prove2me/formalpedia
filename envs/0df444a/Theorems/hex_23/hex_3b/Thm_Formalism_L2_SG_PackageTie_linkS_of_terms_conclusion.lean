-- Prove2me | Theorems.hex_23.hex_3b.Thm_Formalism_L2_SG_PackageTie_linkS_of_terms_conclusion
-- name    : Formalism.L2.SG.PackageTie.linkS_of_terms_conclusion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:32:56.030451+00:00
-- url     : https://prove2.me/theorems/233bbd48-7944-5bdb-967e-5f08121cacaa
-- title:
--   Package Tie: link S of terms conclusion
-- statement:
--   The Package Tie construction uses the link S of terms conclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/PackageTie.lean#L241-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/PackageTie.lean#L241-L253

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PackageTie
open Formalism.MainNotions.S Formalism.MainNotions.S.Draft Formalism.BasicNotions
variable (D : D7) (L : SizeData₂ D)

theorem Formalism.L2.SG.PackageTie.linkS_of_terms_conclusion {u u' : D.what₂.Word} {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (e : τ ≃ D.s.Term u u') (J : (D.s.Cu u' →L[ℂ] D.s.Cu u) →ₗ[ℂ] H)
    {ι : Type} [Fintype ι] (G : Formalism.FourierDecayAlt.Sz.Glob ι) (de : ℕ → ℝ) (T : ℕ) (bb du du' : ℝ)
    (hS : SizeTie D L u u' G de T bb du du')
    (hT : TieAt D.s u u' X e J) (_hP : PairTie D.s u u' X e) (_hV : VecTie D.s u u' X e)
    (hexp : KExpansion D.s u u') (habs : KAbsConv D.s u u')
    (hid : ∀ t : D.s.Term u u', D.s.isId t → D.s.Gterm t = 0) (hK2 : Kpp D.s u u' = 0) (hb : 0 ≤ bb)
    (hPB : ‖X.K0‖ ^ 2 ≤ (1 + (bb ^ 6)⁻¹) * (du * du' / (G.size de T du).Dstar)) :
    L.hsSq u u' ≤ (1 + L.sc.b ^ (-(6 : ℝ))) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar := by sorry
