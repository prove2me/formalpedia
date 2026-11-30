-- Prove2me | Theorems.hex_31.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_loc_stab
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.loc_stab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:40:59.389808+00:00
-- url     : https://prove2.me/theorems/31510ac9-a0b7-5def-a06f-381df164e5ea
-- title:
--   Fr: loc stab
-- statement:
--   The Fr construction uses the loc stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrLoc.lean#L117-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrLoc.lean#L117-L129

import Definitions.hex_7e.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrCore
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.loc_stab {Λ : Submodule (𝓞 E) (n → E)} (k : GL n 𝒜)
    (hk : ∀ u : n → 𝒜, u ∈ hat F Λ ↔ (k : Matrix n n 𝒜) *ᵥ u ∈ hat F Λ) (x : n → E ⊗[F] v.adicCompletion F) :
    x ∈ lv v Λ ↔ ((bc (prV (E := E) v) k : GL n (E ⊗[F] v.adicCompletion F)) : Matrix n n _) *ᵥ x ∈ lv v Λ := by sorry
