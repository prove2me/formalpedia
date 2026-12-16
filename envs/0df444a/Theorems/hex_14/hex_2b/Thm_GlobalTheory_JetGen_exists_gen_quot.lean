-- Prove2me | Theorems.hex_14.hex_2b.Thm_GlobalTheory_JetGen_exists_gen_quot
-- name    : GlobalTheory.JetGen.exists_gen_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:13:53.566163+00:00
-- url     : https://prove2.me/theorems/142b10fa-4512-5d74-aff0-81c78f1a08ce
-- title:
--   Jet Gen: exists gen quot
-- statement:
--   The Jet Gen construction uses the exists gen quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMorphismDeterminantGenerator.lean#L43-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMorphismDeterminantGenerator.lean#L43-L122

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismDeterminantGenerator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetGen
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem GlobalTheory.JetGen.exists_gen_quot {H H' L L' : Type*} [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module B H'] [AddCommGroup L]
    [Module R L] [AddCommGroup L'] [Module B L'] {K I : Type*} [Fintype K] [Fintype I] {g : ℕ}
    (b : Module.Basis K R H) (b' : Module.Basis K B H') (bc : H →ₛₗ[algebraMap R B] H') (hb : ∀ k, bc (b k) = b' k)
    (t : I → B) (N : I → Module.End R H) (hN : ∀ i j, N i * N j = 0) (q : H →ₗ[R] L) (hq : Function.Surjective q)
    (q' : H' →ₗ[B] L') (hq' : Function.Surjective q')
    (hker : LinearMap.ker q' = Submodule.span B {d | ∃ x ∈ LinearMap.ker q, d = bc x + ∑ i, t i • bc (N i x)})
    (e : Module.Basis (Fin g) R L) (δ : L [⋀^Fin g]→ₗ[R] R) (hδ : Submodule.span R {δ} = ⊤) :
    ∃ δ' : L' [⋀^Fin g]→ₗ[B] B, Submodule.span B {δ'} = ⊤ ∧
      ∀ x : Fin g → H, δ' (fun j ↦ q' (bc (x j) + ∑ i, t i • bc (N i (x j)))) = algebraMap R B (δ fun j ↦ q (x j)) := by sorry
