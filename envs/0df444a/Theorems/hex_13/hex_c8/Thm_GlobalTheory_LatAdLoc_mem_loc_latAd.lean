-- Prove2me | Theorems.hex_13.hex_c8.Thm_GlobalTheory_LatAdLoc_mem_loc_latAd
-- name    : GlobalTheory.LatAdLoc.mem_loc_latAd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:44:14.789496+00:00
-- url     : https://prove2.me/theorems/13c84280-2dee-5b85-9e47-30124ed1fa47
-- title:
--   Lat Ad Loc: mem loc lat Ad
-- statement:
--   The Lat Ad Loc construction uses the mem loc lat Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianLocalisationAdelicPointLatticeEq.lean#L52-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianLocalisationAdelicPointLatticeEq.lean#L52-L105

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_92.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LatAdLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.LatAdLoc.mem_loc_latAd (hc : Formalism.BasicNotions.CMData F E) (Q : HeightOneSpectrum (𝓞 E))
    (v : HeightOneSpectrum (𝓞 F)) (hQ : Formalism.L2.Col.IsOver v Q) {N : ℕ}
    (Lb : Submodule (𝓞 E) (Fin N → E)) (hspan : Submodule.span E (Lb : Set (Fin N → E)) = ⊤)
    (x : GL (Fin N) (E ⊗[F] 𝔸)) (w : Fin N → E) :
    w ∈ Formalism.HermitianLatticesTheory.loc (K := E) Q.asIdeal (latAd x Lb) ↔
      afsplitEps E v • (((x⁻¹ : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ
        fun i => ι (w i)) ∈ latS (F := F) 𝔸 𝒮 Lb := by sorry
