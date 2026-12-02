-- Prove2me | Theorems.hex_3d.hex_af.Thm_GlobalTheory_MinorShiftJet_jetAt0_rowForm
-- name    : GlobalTheory.MinorShiftJet.jetAt0_rowForm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:24:55.848139+00:00
-- url     : https://prove2.me/theorems/3daf4d83-8b3b-4cc1-b15d-6e0da2786975
-- title:
--   Minor Shift Jet: jet At0 row Form
-- statement:
--   The Minor Shift Jet construction uses the jet At0 row Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L192-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L192-L214

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K]
variable {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem GlobalTheory.MinorShiftJet.jetAt0_rowForm {n : ℕ} (g : Fin 2) (E : Fin n → I g → K) (E' : Fin n → I (1 - g) → K)
    (Q : MvPolynomial (PVar n) K) (G : MvPowerSeries (Fin n × WV I) K) :
    jetAt0 Q (subst (fun z : Fin n × WV I => rowForm g E E' z.1 z.2) G) =
      jetAt0 (MvPolynomial.aeval (Sum.elim
        (fun u : Fin n × Fin n => ∑ x, MvPolynomial.C (E u.2 x) * MvPolynomial.X (u.1, (⟨g, x⟩ : WV I)))
        (fun u : Fin n × Fin n => ∑ x, MvPolynomial.C (E' u.2 x) *
          MvPolynomial.X (u.1, (⟨1 - g, x⟩ : WV I)))) Q) G := by sorry
