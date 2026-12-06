-- Prove2me | Theorems.hex_26.hex_ae.Thm_GlobalTheory_Survey_ArchimedeanCompatibility_root_eq_one_of_glue
-- name    : GlobalTheory.Survey.ArchimedeanCompatibility.root_eq_one_of_glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:22:08.518604+00:00
-- url     : https://prove2.me/theorems/26ae45cf-ea43-5211-9096-5fd0af7f9858
-- title:
--   Archimedean Compatibility: root eq one of glue
-- statement:
--   The Archimedean Compatibility construction uses the root eq one of glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/ArchimedeanGluing.lean#L39-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/ArchimedeanGluing.lean#L39-L154

import Mathlib
import Definitions.hex_ed.hex_42.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrincipalCongruenceGamma
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ArchimedeanGluing
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ArchimedeanCompatibility
open GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma GlobalTheory.PrincCore
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 800000

theorem GlobalTheory.Survey.ArchimedeanCompatibility.root_eq_one_of_glue {D : D7} (V : HSp D) (hglue : ArchGlue V) {r : ℕ} (hr : V.rank = r) (hr0 : 0 < r) {Comp : Type}
    (X : Comp → Data D.host.E r) (dict : GA D V → Σ c, Frame (X c).Ψ r) (mu : GA D V → ℂ)
    (Kf : Subgroup (GA D V)) (th : ∀ c, (X c).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (hth : ∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) (hD : DictIsUnif V dict Kf th hr) (hmu : MuUnit V dict mu)
    (M : ℕ) (hM : 3 ≤ M) (hK : IsLevelK V M Kf) (k : Comp) (γ γ' : GL (Fin r) D.host.E) (hγ' : γ' ∈ (X k).Γ)
    (hc : ∀ x ∈ (X k).Λ, ∃ y ∈ (X k).Λ, (γ : Matrix (Fin r) (Fin r) D.host.E) *ᵥ x - x = (M : D.host.E) • y)
    (u : D.host.E) (n : ℕ) (hn : 0 < n) (hu : u ^ n = 1)
    (he : (γ' : Matrix (Fin r) (Fin r) D.host.E) = u • (γ : Matrix (Fin r) (Fin r) D.host.E)) : u = 1 := by sorry
