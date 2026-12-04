-- Prove2me | Theorems.hex_0c.hex_8d.Thm_GlobalTheory_GO_exists_plTie_of_core
-- name    : GlobalTheory.GO.exists_plTie_of_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:06:04.705268+00:00
-- url     : https://prove2.me/theorems/0c8d5996-06a6-5254-87b0-f5ab7cdbeb75
-- title:
--   GO: exists pl Tie of core
-- statement:
--   The GO construction uses the exists pl Tie of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfCore.lean#L37-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfCore.lean#L37-L111

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLiftStatement
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbeddingStatement
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrimeStatement
import Definitions.hex_bd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusNontrivialOnInertQuadraticStatement
import Definitions.hex_55.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CosetDecompositionEvenOrderStatement
import Definitions.hex_69.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugationStatement
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO

theorem GlobalTheory.GO.exists_plTie_of_core (X : Fields) (hX : X.Core) (hG : IsGalois ℚ X.E) (hab : ∀ s t : X.E ≃ₐ[ℚ] X.E, s * t = t * s)
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hur : Algebra.IsUnramifiedIn (𝓞 X.E) (Ideal.span {(p : ℤ)}))
    (hin : (Ideal.span {((p : ℕ) : 𝓞 X.Kq)}).IsPrime)
    (hsp : ∀ Q : HeightOneSpectrum (𝓞 X.E), ((p : ℕ) : 𝓞 X.E) ∈ Q.asIdeal → Q ≠ conjPrime₂ Q)
    (m r : ℕ) (lam : X.Tau → DomWeight (m + 1)) (c : ℤ) :
    ∃ (O Kf : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Field Kf) (_ : Algebra O Kf)
      (P : Places p O Kf) (hm : P.m = m), P.r = r ∧ 0 < P.nV ∧
        ∃ T : PlTie X P, T.WtEq (congrArg (· + 1) hm.symm) lam c := by sorry
