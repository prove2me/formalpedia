-- Prove2me | Theorems.hex_27.hex_39.Thm_UpperTheory_V_Ws_diag_mul_uQ
-- name    : UpperTheory.V.Ws.diag_mul_uQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:22.8944+00:00
-- url     : https://prove2.me/theorems/27392261-8a91-54ca-aae0-7e79183fe983
-- title:
--   Ws: diag mul u Q
-- statement:
--   The Ws construction uses the diag mul u Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/MemRamLine.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/MemRamLine.lean#L39-L43

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {R : Type} [CommRing R]

theorem UpperTheory.V.Ws.diag_mul_uQ (d : Fin 4 → R) (ρ σ : R) (h1 : d 1 = ρ * d 0) (h2 : d 2 = σ * d 0) (h3 : d 3 = ρ * σ * d 0) (x y t : R) :
    Matrix.diagonal d * uQ x y t = uQ (ρ * x) (σ * y) (ρ * σ * t) * Matrix.diagonal d := by sorry
