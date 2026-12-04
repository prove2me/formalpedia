-- Prove2me | Theorems.hex_2f.hex_1f.Thm_UpperTheory_V_Loc_exists_dec
-- name    : UpperTheory.V.Loc.exists_dec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:43:25.039974+00:00
-- url     : https://prove2.me/theorems/2f1f7789-b508-5dc1-9afc-c4a806300119
-- title:
--   Loc: exists dec
-- statement:
--   The Loc construction uses the exists dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TateFin.lean#L57-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TateFin.lean#L57-L111

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupEquivLocalGaloisGroup
import Definitions.hex_6a.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual

theorem UpperTheory.V.Loc.exists_dec {v : ℕ} [Fact v.Prime] {G : Type} [Group G] [TopologicalSpace G]
    (φ : G →* GQ v) (hφ : IsOpenEmbedding φ) (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] :
    ∃ (F : IntermediateField ℚ Ω) (_ : NumberField F) (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 F))
      (e : ↥(Dec (F := F) A) ≃* G), IsPlaceOver A w ∧ ((v : ℕ) : 𝓞 F) ∈ w.asIdeal ∧ Continuous e ∧
      Continuous e.symm ∧ locDeg w = φ.range.index ∧ ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (g : ↥(Dec (F := F) A)),
        PadicInt.toZModPow r ((cyc v l (φ (e g)) : ℤ_[l]ˣ) : ℤ_[l]) =
          (cycMod F Ω l r (g : Ω ≃ₐ[F] Ω) : ZMod (l ^ r)) := by sorry
