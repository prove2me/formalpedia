-- Prove2me | Theorems.hex_28.hex_cc.Thm_UpperTheory_V_UnitaryThreeInertia_frame_class_one
-- name    : UpperTheory.V.UnitaryThreeInertia.frame_class_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:56.749398+00:00
-- url     : https://prove2.me/theorems/28cc8fd6-75ce-51ab-bd14-4fa800bcf9ba
-- title:
--   Unitary Three Inertia: frame class one
-- statement:
--   The Unitary Three Inertia construction uses the frame class one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/FrameClassOne.lean#L166-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/FrameClassOne.lean#L166-L268

import Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_ce.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtKer
import Definitions.hex_c4.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ToGalDict
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_37.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FrameClassOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open NumberField Formalism.ConjugateSelfDual UpperTheory.V UpperTheory.V.Base UpperTheory.V.Kum IntermediateField

theorem UpperTheory.V.UnitaryThreeInertia.frame_class_one :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] (c : Coef l) {N : ℕ} [NeZero N] (e : ℕ) (ψ : DirichletCharacter c.O N) (o₁ : ℕ), HostData l e ψ o₁ →
    ∀ (S : Finset Pl) (A : S → ValuationSubring Ω) (F : Frame c.O (Formalism.ConjugateSelfDual.G ℚ Ω) (Gam Ω S) S), IsHostFrame Ω c e ψ S A F →
    F.Cl1 := by sorry
