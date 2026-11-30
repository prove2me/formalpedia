-- Prove2me | Theorems.hex_44.hex_c3.Thm_PositivityTheory_Xgn_FreeNakayamaDescent_basis_of_tower
-- name    : PositivityTheory.Xgn.FreeNakayamaDescent.basis_of_tower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:40.424507+00:00
-- url     : https://prove2.me/theorems/44c3e2f7-6768-5ade-9570-6338ae2f63b0
-- title:
--   Free Nakayama Descent: basis of tower
-- statement:
--   The Free Nakayama Descent construction uses the basis of tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FreeModuleNakayamaDescent.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FreeModuleNakayamaDescent.lean#L26-L51

import Mathlib
import Definitions.hex_be.hex_6e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FreeModuleNakayamaDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FreeNakayamaDescent
open TensorProduct Module

theorem PositivityTheory.Xgn.FreeNakayamaDescent.basis_of_tower (k S T ι : Type) [Field k] [CommRing S] [Algebra k S] [AddCommGroup T]
    [Module k T] [Module S T] [IsScalarTower k S T] [Fintype ι] (c : Basis ι k S) (r : ℕ)
    (y : Fin r → T) (hli : LinearIndependent k (fun q : Fin r × ι => c q.2 • y q.1))
    (hsp : Submodule.span k (Set.range fun q : Fin r × ι => c q.2 • y q.1) = ⊤) :
    Nonempty (Basis (Fin r) S T) := by sorry
