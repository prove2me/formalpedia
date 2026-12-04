-- Prove2me | Theorems.hex_40.hex_59.Thm_P2M_Formalism_IndefR_Fock_IoExist_prod_telescope__2c553ea871da
-- name    : P2M_Formalism_IndefR_Fock_IoExist_prod_telescope__2c553ea871da
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:57.212899+00:00
-- url     : https://prove2.me/theorems/40591719-ccc3-5b34-bb66-360edd391a43
-- title:
--   P2 M Formalism Indef R Fock Io Exist prod telescope  2c553ea871da: P2 M Formalism Indef R Fock Io Exist prod telescope  2c553ea871da
-- statement:
--   The P2 M Formalism Indef R Fock Io Exist prod telescope  2c553ea871da construction uses the P2 M Formalism Indef R Fock Io Exist prod telescope  2c553ea871da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L577-L585
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L577-L585

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}

theorem P2M_Formalism_IndefR_Fock_IoExist_prod_telescope__2c553ea871da {M : Type*} [CommMonoid M] (g : ℕ → M) (f : ℕ → ℕ) (hf : Antitone f) (P : ℕ)
    (h0 : ∀ i, P ≤ i → f i = 0) :
    ∏ i ∈ Finset.range P, (∏ α ∈ Finset.range (i + 1), g α) ^ (f i - if i + 1 < P then f (i + 1) else 0) =
      ∏ α ∈ Finset.range P, g α ^ f α := by sorry

alias «Formalism».«IndefR».«Fock».«IoExist».«prod_telescope'» := P2M_Formalism_IndefR_Fock_IoExist_prod_telescope__2c553ea871da
