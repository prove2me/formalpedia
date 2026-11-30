-- Prove2me | solution 1 for MacMahon.orientedColouring_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:45:04.126757+00:00
-- url     : https://prove2.me/submissions/ba66ade9-a0ad-400f-977e-5fe1ccee7fe3

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Theorems.hex_99.hex_3f.Thm_MacMahon_face_colours_valid
public import Theorems.hex_85.hex_0b.Thm_MacMahon_rotation_composition
public import Theorems.hex_40.hex_52.Thm_MacMahon_rotation_inverse
public import Theorems.hex_30.hex_42.Thm_MacMahon_rotations_distinct
public import Theorems.hex_01.hex_f9.Thm_MacMahon_varieties_distinct


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution : Function.Injective orientedColouring := by
  rintro ⟨⟨⟨i,j⟩,hij⟩,r⟩ ⟨⟨⟨u,v⟩,huv⟩,s⟩ heq
  have hf : ∀ f : Fin 6, faceColours i j (rotations r f) =
      faceColours u v (rotations s f) :=
    fun f => congrArg (fun e : Colouring => (e f).val) heq
  obtain ⟨si,hsi⟩ := rotation_inverse s
  obtain ⟨t,ht⟩ := rotation_composition r si
  have hvar : i = u ∧ j = v := varieties_distinct i j hij u v huv t (by
    intro f
    rw [ht f]
    have hh := hf (rotations si f)
    rwa [hsi f] at hh)
  obtain ⟨rfl,rfl⟩ := hvar
  have hrs : r = s := rotations_distinct (funext (fun f =>
    (face_colours_valid _ _ hij).1 (hf f)))
  subst s
  rfl
end MacMahon
