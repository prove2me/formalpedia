-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam3.sameTypes_base3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:07:27.404869+00:00
-- url     : https://prove2.me/submissions/21df069c-12d3-4a2c-a8b8-879f88b4c0a7

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_ec.hex_3f.Thm_Formalism_L2_DIV_InertDat3_sameTypes_self3
import Theorems.hex_4a.hex_b2.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_mono
import Theorems.hex_ea.hex_ea.Thm_Formalism_L2_DIV_DefFam_inBlock_rows
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)
namespace Formalism.L2.DIV.DefFam3
theorem _root_.solution {s : ℕ} (h : F3.Ok3 s) (P : Subgroup G) (ψ : P →* Kˣ) {Zs : DefSub F3.amb3}
    (hin : Zs.InBlock) :
    (F3.F.R F3.F.μ0).Z0 (F3.F.lvl P ψ) (Zs.Z F3.F.μ0) ≤
      (F3.F.R F3.F.μ0).inV0 (F3.F.lvl P ψ) (Col.eigSum (F3.RI F3.F.μ0).opAll (F3.IsType3 (F3.RI F3.F.μ0) id)) :=
  ((F3.F.R F3.F.μ0).good_part_coordinates_mono _ (DefFam.inBlock_rows (F := F3.F) (Zs := F3.toSub2 Zs) hin F3.F.μ0)).trans
    ((F3.RI F3.F.μ0).sameTypes_self3 (F3.F.lvl P ψ) h.ok2.conj (h.ok2.what₂ F3.F.μ0) (h.what₂ F3.F.μ0) h.ok2.irr)
end Formalism.L2.DIV.DefFam3
