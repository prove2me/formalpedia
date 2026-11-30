-- Prove2me | Theorems.hex_13.hex_83.Thm_UpperTheory_V_Base_shaDecompSign
-- name    : UpperTheory.V.Base.shaDecompSign
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:39:47.912903+00:00
-- url     : https://prove2.me/theorems/1383e344-8336-57c6-a30e-62dd0e18ec05
-- title:
--   Base: sha Decomp Sign
-- statement:
--   The Base construction uses the sha Decomp Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/ShaDecompSign.lean#L30-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/ShaDecompSign.lean#L30-L54

import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_80.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ShaLenEq
import Definitions.hex_27.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoBase
import Definitions.hex_06.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenEigSign
import Definitions.hex_95.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalQuot
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_c2.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ShaDecompSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base

theorem UpperTheory.V.Base.shaDecompSign :
    ∀ (k E Ω : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Field Ω] [Algebra k E] [Algebra k Ω] [Algebra E Ω]
      [IsScalarTower k E Ω] [IsAlgClosure k Ω] [IsAlgClosure E Ω] [IsAbelianGalois k E] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [HasEnoughRootsOfUnity O (Monoid.exponent (E ≃ₐ[k] E))]
      [Fintype ((E ≃ₐ[k] E) →* Oˣ)] (D : LData E Ω l) (e : ℤ), l ≠ 2 → ∀ (c : E ≃ₐ[k] E) (s : ℤˣ), c * c = 1 → ∀ T : Finset ((E ≃ₐ[k] E) →* Oˣ),
      (∀ ψ, ((ψ c : Oˣ) : O) = ((s : ℤ) : O) → ψ ∈ T) →
      Module.length ℤ_[l] ↥(Sha D e ⊓ Module.End.eigenspace (galoisActionOnCohomology D e c.toRingEquiv) ((s : ℤ) : ℤ_[l])) * eO l O ≤ ∑ ψ ∈ T, Module.length O (shaEig (twist₂ l (chiO k Ω l O ^ (-e))) l (galOf k E Ω) ⊤ ((ψ.comp (AlgEquiv.restrictNormalHom E)).comp (⊤ : Subgroup (G k Ω)).subtype)) := by sorry
