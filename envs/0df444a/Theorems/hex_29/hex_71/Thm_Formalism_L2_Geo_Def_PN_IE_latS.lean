-- Prove2me | Theorems.hex_29.hex_71.Thm_Formalism_L2_Geo_Def_PN_IE_latS
-- name    : Formalism.L2.Geo.Def.PN.IE_latS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T12:48:55.627431+00:00
-- url     : https://prove2.me/theorems/2971c42a-9eff-4236-bb19-9de7ab529b38
-- title:
--   PN: IE lat S
-- statement:
--   The PN construction uses the IE lat S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/PNeatB.lean#L46-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/PNeatB.lean#L46-L72

import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def Formalism.L2.Geo.Def.PN
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)

theorem Formalism.L2.Geo.Def.PN.IE_latS (Λ : Submodule (𝓞 E) (n → E)) (v : HeightOneSpectrum (𝓞 F))
    {h : n → E ⊗[F] v.adicCompletion F}
    (hh : h ∈ latS (F := F) (v.adicCompletion F)
      (tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) Λ) :
    (fun i => afsplitIE v (h i)) ∈ latS (F := F) 𝔸 𝒮 Λ := by sorry
