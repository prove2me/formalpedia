-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConstTerm.periodic_integrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:35:02.872829+00:00
-- url     : https://prove2.me/submissions/4800acc6-fabf-4b8a-8188-862b77714100

import Definitions.hex_67.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_BlockMatrixIdentity_BlockMatOne
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CuspRep_unip_add
import Theorems.hex_12.hex_c8.Thm_GlobalTheory_CuspRep_unip_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl PositivityTheory.Affgl.CT Topology Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConstTerm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.ConstTerm
theorem _root_.solution (φ : GA E a → ℂ) (hl : ∀ (γ : GL (Fin a) E) (g : GA E a), φ (ratGL E a γ * g) = φ g)
    (g : GA E a) {n : BlockIx a r → Ad E} (hn : n ∈ ratN E a r) (x : BlockIx a r → Ad E) :
    φ (unip (n + x) * g) = φ (unip x * g) := by
  obtain ⟨y, rfl⟩ := hn
  have e : (AddMonoidHom.compLeft (algebraMap E (Ad E)).toAddMonoidHom (BlockIx a r)) y =
      fun p => algebraMap E (Ad E) (y p) := rfl
  rw [e, unip_add, unip_algebraMap, mul_assoc, hl]
end GlobalTheory.CompanionTheory.ConstTerm
