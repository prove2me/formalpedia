-- Prove2me | Theorems.hex_37.hex_ae.Thm_GlobalTheory_AltLattice_exists_sympl_basis
-- name    : GlobalTheory.AltLattice.exists_sympl_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:50:22.616532+00:00
-- url     : https://prove2.me/theorems/37aedd7e-3f04-5500-b2af-eb7784bf4644
-- title:
--   Alt Lattice: exists sympl basis
-- statement:
--   The Alt Lattice construction uses the exists sympl basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPairingOnLattice.lean#L133-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPairingOnLattice.lean#L133-L209

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFormLatticeIntegralityStatement
import Definitions.hex_67.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealGeneratesDualVectorStatement
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealDualVectorIntegralStatement
import Definitions.hex_eb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorPairingOneIdealMultipleStatement
import Definitions.hex_3a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealPairOfVectorsStatement
import Definitions.hex_61.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealCoprimeElementExistsStatement
import Definitions.hex_29.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPairingOnLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AltLattice
variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module F V]

theorem GlobalTheory.AltLattice.exists_sympl_basis (hV : Module.finrank F V = 2) (L : Set V) (hL0 : (0 : V) ∈ L)
    (hLadd : ∀ x ∈ L, ∀ x' ∈ L, x + x' ∈ L) (hLsmul : ∀ (a : 𝓞 F), ∀ x ∈ L, (a : F) • x ∈ L)
    (M 𝔟 : FractionalIdeal (𝓞 F)⁰ F) (hM : M ≠ 0) (h𝔟 : 𝔟 ≠ 0) (P : V → V → F)
    (halt : ∀ x ∈ L, ∀ x' ∈ L, P x x' = -P x' x)
    (hadd : ∀ x₁ ∈ L, ∀ x₂ ∈ L, ∀ x' ∈ L, P (x₁ + x₂) x' = P x₁ x' + P x₂ x')
    (hsmul : ∀ (a : 𝓞 F), ∀ x ∈ L, ∀ x' ∈ L, P ((a : F) • x) x' = (a : F) * P x x')
    (hval : ∀ x ∈ L, ∀ x' ∈ L, P x x' ∈ M * 𝔟)
    (hspan : ∀ t ∈ M * 𝔟, t ∈ Submodule.span (𝓞 F) {t | ∃ x ∈ L, ∃ x' ∈ L, t = P x x'}) :
    ∃ ω₁ ω₂ : V, (∀ x, x ∈ L ↔ ∃ m ∈ M, ∃ β ∈ 𝔟, x = m • ω₁ + β • ω₂) ∧
      ∀ m ∈ M, ∀ β ∈ 𝔟, ∀ m' ∈ M, ∀ β' ∈ 𝔟,
        P (m • ω₁ + β • ω₂) (m' • ω₁ + β' • ω₂) = β * m' - m * β' := by sorry
