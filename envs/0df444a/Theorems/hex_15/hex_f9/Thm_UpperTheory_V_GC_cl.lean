-- Prove2me | Theorems.hex_15.hex_f9.Thm_UpperTheory_V_GC_cl
-- name    : UpperTheory.V.GC.cl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:21.627849+00:00
-- url     : https://prove2.me/theorems/15f97f60-cd8c-53af-afd4-ae3ea7821ec3
-- title:
--   GC: cl
-- statement:
--   The GC construction uses the cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/EqOneOfPow.lean#L68-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/EqOneOfPow.lean#L68-L252

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_ce.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtKer
import Definitions.hex_c4.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ToGalDict
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_EqOneOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
open UpperTheory.V.Base UpperTheory.V.Kum

theorem UpperTheory.V.GC.cl :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (Φ : Fr.Frame l k) (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (π : G F Ω →* Φ.Γ) (ι : ∀ v, Φ.Gv v →* G F Ω) (A : Φ.V → ValuationSubring Ω) (pl : Φ.V → HeightOneSpectrum (𝓞 F)) (e : Φ.Inf ≃ InfinitePlace F) (c : Φ.Inf → G F Ω), FLink l Φ S K π ι A pl e c → ∃ h : ℕ, h ≠ 0 ∧ ∀ (B : Type) [CommGroup B] [Finite B], IsPGroup l B → ∀ χ : Φ.G0 →* B,
    IsOpen (χ.ker : Set Φ.G0) → (∀ p : Φ.V × Bool, ∀ g ∈ Φ.Iv p.1, χ (Φ.loc2 p g) = 1) → ∀ g, χ g ^ h = 1 := by sorry
