-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam3.side_Types3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:53:43.109227+00:00
-- url     : https://prove2.me/submissions/5824c52a-0494-4960-8426-f458343f90a9

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_45.hex_5f.Thm_Formalism_L2_DIV_InertDat3_inert_parts_span_top
import Theorems.hex_29.hex_57.Thm_Formalism_L2_DIV_DefFam3_stable3_lifts
import Theorems.hex_55.hex_df.Thm_Formalism_L2_Col_eigSum_mono
import Theorems.hex_4a.hex_b2.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_mono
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
theorem _root_.solution {s : ℕ} (h : F3.Ok3 s) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub F3.amb3) (hst : Zs.Stable)
    (hsep : F3.TypesSep3) (hsame : F3.SameTypes3 P ψ Zs) : (F3.side3 P ψ Zs).Types :=
  fun j => (F3.LI j F3.F.μ0).inert_parts_span_top (F3.F.lvlA P ψ) (Zs.Zl j F3.F.μ0) h.ok2.conj (h.ok2.lifts j F3.F.μ0)
    (h.lifts j F3.F.μ0) h.ok2.irr (stable3_lifts hst j F3.F.μ0) (fun p : F3.base3.Ix => F3.tr3 j p.1)
    (fun p p' hpp => hsep p.1 p.2 p'.1 p'.2 (fun e => hpp (Subtype.ext e)) j)
    ((hsame j).trans ((F3.F.L j F3.F.μ0).good_part_coordinates_mono _
      (Col.eigSum_mono fun _ ⟨p, hp, hx⟩ => ⟨⟨p, hp⟩, hx⟩)))
end Formalism.L2.DIV.DefFam3
