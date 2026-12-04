-- Prove2me | Theorems.hex_07.hex_45.Thm_Formalism_MainNotions_G_KAat_latK_tr
-- name    : Formalism.MainNotions.G.KAat.latK_tr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:53:40.104282+00:00
-- url     : https://prove2.me/theorems/07454cc5-a169-5726-b85c-c4c38ebb5a51
-- title:
--   KAat: lat K tr
-- statement:
--   The KAat construction uses the lat K tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ToLEInvApply.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ToLEInvApply.lean#L125-L130

import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {N : ℕ}

theorem Formalism.MainNotions.G.KAat.latK_tr (J : Matrix (Fin N) (Fin N) E) (a : 𝓞 E) (y κ₀ : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (Lb : Submodule (𝓞 E) (Fin N → E)) (γ₀ : GL (Fin N) E) (hγ : γ₀ ∈ UJ (sp.cm.sig : E →+* E) J) (hκ : HatStab Lb κ₀) :
    latK sp J a (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀) Lb = (latK sp J a y Lb).map
      (((stdG (sp.cm.sig : E →+* E) J γ₀ : (Fin N → E) ≃ₗ[E] (Fin N → E)) : (Fin N → E) →ₗ[E] (Fin N → E)).restrictScalars (𝓞 E)) := by sorry
